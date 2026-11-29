import TcpLayerTopDataGeneralGoReact
import TcpLayerTopDataGeneralGoAdvRow
import TcpLayerTopCloseArriveTwRfc
set_option warningAsError false -- WIP sorry pass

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
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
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
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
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
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr3.take j))) y = true ∧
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
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr3.take j))) y = true ∧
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
    lastAck a p1 = false ∧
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

/-- An ACK that first settles crossed SYN options agrees with both sides'
offers already present in the trace. -/
def CrossingAckCompatible (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  crossingSyns p = true → crossingOptionsSettled p = false →
  crossingAckSeen (p ++ [.received x]) = true →
  (windowScaleSeen p = false → a.rcvShift = 0 ∧ a.sndShift = 0) ∧
    ((!((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
        (ourSyns p).any (fun o => !o.tsValues.isEmpty))) = true → a.tsOk = false)

private theorem crossingAckCompatible_of_settled {a : Agreed} {p : List Event} {x : Rx}
    (settled : crossingSyns p = true → crossingOptionsSettled p = true) :
    CrossingAckCompatible a p x := by
  intro crossed unsettled _
  rw [settled crossed] at unsettled
  cases unsettled

/-- Append a processed non-SYN receive that can first settle crossed SYN options. -/
theorem validTraceUntimed_snoc_process_open_compatible {Secret : Type}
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
    (hcompat : CrossingAckCompatible a p x)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  have agreed := TcpLayerTopCloseArriveTwRfc.agreedOk_snoc_tw_nonSyn hno_syn
    (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed hvalid) hcompat
  have event : EventOk net (cfgOf secret) a (p, .received x) :=
    ⟨agreed, hend,
      (fun h => by rw [hnar] at h; cases h),
      (fun h => by rw [hnpa] at h; cases h),
      (fun h acked => by rw [hla h] at acked; cases acked),
      (fun h => by rw [hntw] at h; cases h),
      hrecv⟩
  exact TcpLayerTopDataRfcRx.validTraceUntimed_snoc_received hvalid hports
    (fun cap someCap => by rw [hcap_none] at someCap; cases someCap) htime event

#print axioms validTraceUntimed_snoc_process_open_compatible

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
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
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
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hest]; intro hh; cases hh
  have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
    have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hsynA]; rfl
  have hnla : lastAck inc.agreed inc.proto = false := by
    have h := (hm.state_sync hft).2.2.1
    rw [hest] at h; exact h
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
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
        rs) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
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
      ArriveTextOpenPost (bufLaw laws) (runsLaw laws) c5 c6 sg bytes ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsui := (hRows.syn_una_iss_sync at_ c hslot hft).2
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest
      hrfin hnoKept hfin hverd hce_back hbytes hdata samp hsamp
  have hearly : c'.early = c6.early := by
    by_cases h6c : c6.state = .Closed
    · rw [hcl h6c]
    · obtain ⟨u, -, hu⟩ := hncl h6c; rw [hu]
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  let t := (tcpHostForm config.receive_bytes key).clock l now
  have hrecvx := hx.1
  have hxt : x.t = t := hnow
  -- `SND.ISS < SND.UNA` on an ESTABLISHED row.
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hlt | hge
    · exact hlt
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  -- The host's times are at most the call's clock.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ t := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hxt]; omega
  obtain ⟨hurg_ok, hurg_new, hnone, hsome, hur, hlo, hsignal⟩ :=
    go_slice_text_urgent (bufLaw laws) (runsLaw laws) env hmatch0 (Or.inl hest) hrfin hk
      (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open hx.2.2.2.2.2) hseg hurgp rfl (phase_synchronized_of_established hx.2.2.2.2.1) rfl hncl
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    constructor <;> intro impossible <;> cases impossible
  obtain ⟨hreads, hnp⟩ := go_slice_reads_adv config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hcs_nm env hmatch0 hest hiu
    hnet hrecvx rfl hsyn hchallenge hurg_ok hurg_new (hports _) htimeH hlocal hret hfits hdispatch
    (hreact _ optUrg) hrs (hstep _ optUrg)
  refine ⟨hrecvx, hreads, ?_, hnone, hsome, hur, hlo, hsignal, hx.2.2.2.2.2, hncl⟩
  · rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact hnp

#print axioms goStep_adv_react_reads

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
    (hsome : ∀ n, optUrg = some n → UrgentSet c c' n) :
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
      rto_est := est }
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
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
        rs) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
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
  obtain ⟨c5, c6, h6, hk, hearly, hread⟩ := goStep_adv_react_reads
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hrfin hnoKept hfin hverd hurgp hce_back hbytes hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch optRtt optCong emitCwndRed hreact rs hrs hstep
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  obtain ⟨hrecvx, hreads, hnp, hnone, hsome, _, _, _, hpost, htail⟩ := hread
  have hst6 : c6.state = .Established := by rw [hpost.1]; exact hk.2.2.2.1.trans hest
  obtain ⟨u, _, hfinal⟩ := htail (by rw [hst6]; intro h; cases h)
  have gen : c'.generation = c.generation := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.1
  have ends : c'.ends = c.ends := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.1
  have state : c'.state = .Established := by rw [hfinal]; exact hst6
  have clk : c'.now = c.now := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.1
  have adv : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
    rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.2.2.2.1
  have defbit : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have takepost := hpost.2.2.2.2.2.2.2
    dsimp only [TakeTextBytesPost] at takepost
    have postmask := takepost.2.2.2.2.2.2.2.2.2.1
    rw [hfinal]
    exact postmask.trans hk.2.2.2.2.2.2.2.2.2.1
  refine ⟨hrecvx, hnp, fun hok est => ?_⟩
  exact procOut_of_adv (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
    (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
    hreads gen ends (by rw [state]; intro h; cases h) (by rw [state]; intro h; cases h) clk defbit
    adv (fun hn => (hnone hn).2) hsome hok est

#print axioms goStep_adv_react

/-- The host processing facts for an advancing receive that left the
native reports alone. The receive decision and host frames come from its
selected row, and the processed row supplies its remaining invariant. -/
theorem go_adv_no_urgent_procOut {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c final : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {x : Rx} {m : RecvMore}
    (relation : TcpTopRel mem laws config key s l h)
    (hostReads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s at_ c)
    (record : cs (slotRecordId at_ c) = init ++ [inc])
    (rowMatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (priorState : c.state = .Established) (finalState : final.state = .Established)
    (native : TcpLayerTopCloseArriveTextSpec.TextHostFrame c final)
    (reports : final.reports = c.reports)
    (clock : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (time : x.t = c.now.val)
    (receive : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (action : x.d.action = .process)
    (noSyn : x.seg.header.flags.syn = false) (noUrg : x.seg.header.flags.urg = false)
    (challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (route : network inc.pair = some net)
    (ports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (localAddress : m.localAddress = net.localAddress)
    (returns : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (fits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address)
    (dispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (fresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (receiveReactions : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) x m optRtt none optCong emitCwndRed)
    (rs : List (Entry Msg)) (reactions : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (trace : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt none optCong emitCwndRed) rs) :
    let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
    let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log) inc'.start.isReopened ∧
    (ProcRowOk mem laws config key s' l' at_ final inc' → TcpLayerTopRowRecovery.RtoEst final inc' →
      ProcOut mem laws config key s' cs l ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c final init inc x m rest inc' none) := by
  intro es rest inc' l'
  have connected : HasFourTuple c.state := by rw [priorState]; trivial
  have synAcked : c.send.iss.val < c.send.una.val := by
    apply Nat.lt_of_le_of_ne env.iss_le_una
    intro same
    rcases (rows.syn_una_iss_sync at_ c slot connected).2 (UScalar.eq_of_val_eq same.symm) with
      h | h | h | h <;> rw [priorState] at h <;> cases h
  have xClock := time.trans clock
  have earlier : ∀ e ∈ toHostLog l, ∀ t, e.time = some t → t ≤ x.t := by
    intro e member t read
    have before := relation.clock_inv.host_time_le e member t read
    have advance : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [relation.clock_inv.clock_eq]
      exact TcpLayerTopDataKept.latest_le_clock l now
    rw [xClock]
    omega
  have noOffset : rxUrgentOffset inc.agreed inc.proto x = none := by
    simp only [rxUrgentOffset, rxUrgent, noUrg, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨reads, clear⟩ := go_slice_reads_adv config.receive_bytes key net (bufLaw laws) (runsLaw laws)
    hostReads record env rowMatch priorState synAcked route receive action noSyn challenge
    (fun _ impossible => by cases impossible) (fun _ _ _ someOffset _ _ => by
      rw [noOffset] at someOffset
      cases someOffset) ports earlier localAddress returns fits dispatch receiveReactions reactions trace
  have reacts : ∀ e ∈ es, Reaction e ∧ e.time = x.t := by
    dsimp only [es]
    rw [burstEs_append]
    simpa only [TcpLayerTopDataProcBurst.optEntry_none, List.append_nil] using
      reactions_at x.t optRtt optCong emitCwndRed rs reactions
  have restEntries : rest = es.map (reactCall (slotRecordId at_ c)) := by
    unfold rest es advRest
    rw [burstEs_append]
    simp only [TcpLayerTopDataProcBurst.optEntry_none, List.append_nil, List.map_append]
  have proto : inc'.proto = inc.proto ++ Event.received x :: proj es := by
    rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto, List.append_assoc]
    rfl
  have acks := go_slice_acks_react (x := x) (m := m) (optUrg := none) (rs := es) rest reacts
    relation hostReads rows record rowMatch xClock fresh
  refine ⟨?_, fun ok est => ?_⟩
  · rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact clear
  refine {
    time := xClock
    rest_internal := ?_
    rest_reports := ?_
    rest_urgent := fun _ impossible => by cases impossible
    reads := reads
    carried := rfl
    syns := ?_
    acks := by simpa only [TcpLayerTopDataProcBurst.optEntry_none, List.nil_append] using acks
    gen := native.generation
    ends := native.ends
    not_closed := by rw [finalState]; intro impossible; cases impossible
    not_listen := by rw [finalState]; intro impossible; cases impossible
    now_le := by rw [native.clock, clock]
    deferred := native.deferred
    reports_none := fun _ => by unfold rowPendingReports; rw [reports]; exact ⟨rfl, rfl⟩
    reports_some := fun _ impossible => by cases impossible
    advice := native.advice
    ok := ok
    agreed := fun _ => rfl
    burst := TcpLayerTopDataGeneralGo.burst_of_procInc inc x m
      fun e he => reaction_ackObs (reacts e he).1
    rto_est := est }
  · intro e member
    rw [restEntries] at member
    obtain ⟨entry, seen, rfl⟩ := List.mem_map.mp member
    exact reactCall_internal (reacts entry seen).1 (reacts entry seen).2
  · intro e member report same
    rw [restEntries] at member
    obtain ⟨entry, seen, rfl⟩ := List.mem_map.mp member
    exact (reactCall_not_report same).elim
  · rw [proto]
    exact TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet _ _
      (fun e member => by
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨rfl, fun r same => by cases same; exact noSyn⟩
        · obtain ⟨⟨t, rfl⟩, -⟩ := proj_reactions reacts e later
          exact ⟨rfl, fun r same => by cases same⟩)
      (rows.all_syns_ws _ rowMatch.in_names inc (by rw [record]; simp))

#print axioms go_adv_no_urgent_procOut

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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    -- the ACK `arrive_ack_with` selects advances SND.UNA
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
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
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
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
        f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_ack_peer_sync →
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
        f ≠ .last_send_rto →
        f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc') →
        ProcOut mem laws config key s' cs l
          ((tcpHostForm config.receive_bytes key).clock l now)
          at_ c c' init inc x m rest inc' optUrg ∧
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨c5, c6, h6, hk, hearly, hread⟩ := goStep_adv_react (s' := s') hrel hR hRows hslot
    hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd
    hurgp hce_back hbytes hdata hnet m hlocal hret samp hsamp hports hfits hdispatch hfresh
    optRtt optCong emitCwndRed hreact rs hrs hstep
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  obtain ⟨hrecvx, hnp, himp⟩ := hread
  refine ⟨hrecvx, fun hfields => ?_⟩
  have hx : x = openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp := by
    show _ = openRx c c.now.val bts arv .process (ce && ecnOn c) _ samp
    rw [hearly]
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
    hgo hrun hest hrfin hnoKept hfin hverd hlift hadv hce_back samp hsamp m hx
    (adv_reactEntry x.t optRtt optUrg optCong emitCwndRed rs hrsx) rfl rfl
    (toHostLog_advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs)
    w_rto_hold w_karn_covered optRtt _ hes_split
    (tail_noRtt x.t optUrg optCong emitCwndRed rs hrs_rtt) w_rtt_native htime w_rtt_contained
    ?_ (fun hn => absurd hnp hn) hclk hnow').elim
    fun hrow hcont => ⟨himp hrow (fun _ => hcont), hcont⟩
  · intro f h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
      h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h39s repairField h40 h41 h42 h43 h44 h45 h46
      h47 h48 h49 h50 h51 h52 h53
    by_cases hnpo : f = .no_pending_obl
    · subst hnpo
      exact hnp
    · exact hfields f h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
        h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h39s repairField h40 h41 h42 h43
        h44 h45 h46 hnpo h47 h48 h49 h50 h51 h52 h53

#print axioms goStep_adv

/-- Per-row state and settings checks for an established row after receive. -/
structure EstablishedRowFacts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (row : conn.Conn Bf Rn) : Prop where
  no_reset : row.reset = conn.Reset.None
  no_close_report : row.reports.close = conn.CloseReport.None
  send_fin_none : row.send.fin = conn.Fin.None
  syn_acked : row.send.iss.val < row.send.una.val
  receive_capacity_shift :
    tcpShiftFor ((bufLaw laws).view row.recv_buffer.storage).length = tcpShiftFor config.receive_bytes.val
  syn_retry_limit : row.retrans.r2_syn_ms = 180000#u64
  timestamp_offset :
    let net := match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    row.send_cold.ts_offset.val =
      (tcpTsOffset key net (UInt16.ofNat row.ends.local_port.val)
        (UInt16.ofNat row.ends.remote_port.val)) % 4294967296
  receive_shift : row.agreed.receive_shift.val =
    (match row.agreed.scaling with
     | .On => tcpShiftFor config.receive_bytes.val
     | .Off => 0)
  generation_positive : 0 < row.generation.val
  receive_capacity : config.receive_bytes.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length
  early_capacity : config.runs.val ≤ ((runsLaw laws).view row.early.rows).length
  send_shift_bound : row.agreed.send_shift.val ≤ 14
  receive_shift_bound : row.agreed.receive_shift.val ≤ 14
  recv_irs_lower : seq.CYCLE.val ≤ row.recv.irs.val
  recv_irs_le_next : row.recv.irs.val ≤ row.recv.next.val
  recv_span : row.recv.edge.val - row.recv.next.val ≤ 1073741824
  recv_scaled_span : row.recv.edge.val - row.recv.next.val ≤ 65535 * 2 ^ row.agreed.receive_shift.val
  recv_edge_upper : row.recv.edge.val < seq.LIMIT.val - 1

/-- Timer and clock facts of the selected row after recording receive activity. -/
structure EstablishedIdleFacts {B E : Type} (row : conn.Conn B E) : Prop where
  keep_alive_ms : row.keep_alive_ms = seq.FAR ∨
    (1 ≤ row.keep_alive_ms.val ∧ row.keep_alive_ms.val ≤ seq.FAR.val / 4)
  user_timeout_ms : row.user_timeout_ms = seq.FAR ∨
    (1 ≤ row.user_timeout_ms.val ∧ row.user_timeout_ms.val ≤ seq.FAR.val / 4)
  idle_off : row.idle = .Off ↔ row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR
  keep_alive_from : row.keep_alive_from.val ≤ row.now.val
  una_since : row.retrans.una_since.val ≤ row.now.val
  outstanding_since : row.outstanding_since.val ≤ row.now.val
  last_heard : row.last_heard.val ≤ row.now.val
  probe_since : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ row.now.val
  user_timeout_valid : row.user_timeout_at ≠ seq.FAR →
    row.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple row.state ∧
      (row.send.una.val < row.send.max.val ∨
        (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))
  idle_positive : row.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row ∧
      ∃ armed, armed ≤ row.now.val ∧ armed < row.timers.idle.val
  idle_deadlines : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.keep_alive_ms = seq.FAR → row.keep_alive_owed = .No) ∧
    (row.idle = .Off →
      row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR ∧ row.keep_alive_owed = .No) ∧
    (row.idle = .On →
      row.keep_alive_at.val = keepAliveDeadline row ∧ row.user_timeout_at.val = userTimeoutDeadline row)
  wake : row.timers.wake.val = min row.timers.retransmit.val
    (min row.timers.ack.val (min row.timers.time_wait.val
      (min row.timers.persist.val row.timers.idle.val)))

/-- Receive and sender observations that depend on the processed reaction. -/
structure PendingFinObservers {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn B E) (inc : Inc Msg) : Prop where
  timestamps : Fld.ts_sync.holds lwB lwE l nm row inc
  congestion : Fld.cong_sync.holds lwB lwE l nm row inc
  ecn : Fld.ecn_sync.holds lwB lwE l nm row inc
  owed : Fld.owed_sync.holds lwB lwE l nm row inc
  alive : Fld.alive_sync.holds lwB lwE l nm row inc
  cubic : Fld.cubic_sync.holds lwB lwE l nm row inc

private theorem karn_cleared_by_loss_reaction {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {row : conn.Conn B E} {l : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (cleared : row.karn.active = false)
    (reaction : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e)
    {j t : Nat} {position : UInt32} (loss : es[j]? = some (.lossDetected t position)) :
    Fld.karn_sync.holds lwB lwE l nm row (procInc inc (.received x m :: es)) := by
  dsimp only [Fld.holds]
  intro _
  constructor
  · rw [cleared]
    intro active
    cases active
  · rw [TcpLayerTopDataGeneralGoLog.procInc_entries, ← List.singleton_append, ← List.append_assoc]
    intro _ _ i sent more _ entry _ _ _ _ _ _
    let prefixLog := entries inc.log ++ [Entry.received x m]
    have sendBefore : i < prefixLog.length := by
      by_contra late
      have outside : prefixLog.length ≤ i := Nat.le_of_not_gt late
      change (prefixLog ++ es)[i]? = _ at entry
      rw [List.getElem?_append_right outside] at entry
      rcases reaction (.sent sent more) (List.mem_of_getElem? entry) with
        ⟨_, _, impossible⟩ | ⟨_, _, impossible⟩ | ⟨_, _, impossible⟩ |
        ⟨_, impossible⟩ | ⟨_, _, impossible⟩ <;> cases impossible
    let point := prefixLog.length + j
    have pointGe : prefixLog.length ≤ point := Nat.le_add_right _ _
    have pointEntry : (prefixLog ++ es)[point]? = some (.lossDetected t position) := by
      rw [List.getElem?_append_right pointGe, Nat.add_sub_cancel_left]
      exact loss
    have pointBound := (List.getElem?_eq_some_iff.mp pointEntry).1
    exact Or.inr ⟨point, .lossDetected t position, sendBefore.trans_le pointGe, pointBound, pointEntry, trivial⟩

/-- The row parts an advancing ACK with a pending FIN may change (`goStep_adv_pending_fin`):
every part but the state, the clock, ISS, SND.MAX, the send FIN, the Agreed, the ends,
the user settings and the repair claim. -/
def advReactChanged : List TcpLayerTopFrame.Part :=
  [.bound, .reopenFromTw, .offerTs, .ecnEnabled, .ecnState, .sendUna, .sendNext, .sendWindow,
    .sendWl, .sendMaxWindow, .sendBuffer, .recvNext, .recvEdge, .recvIrs, .recvFin, .recvBuffer,
    .recvEarly, .recvUrgent, .recvUnack, .recvColdUrgent, .recvColdTs, .recvColdFin, .sendColdTs,
    .sendColdLoss, .sendColdUrgent, .rxAckWindow, .tsRecent, .lastAckSent, .ackOwed,
    .retransState, .congestion, .cubic, .timersAck, .timersRetransmit, .probesUnanswered, .idle,
    .lastHeard, .keepAliveFrom, .keepAliveOwed, .probeAnswered, .outstandingSince, .rtt, .karn,
    .crossing]

/-- The groups of log observers that step keeps: the record names and the bytes sent. -/
def advReactKept : List TcpLayerTopFrame.Obs := [.names, .bytesSent]

/-- The fields an advancing ACK with a pending FIN carries by the frame. -/
def advReactCarried : List Fld :=
  [.in_names, .sent_le_now, .pair_eq, .syn_recv_not_resumed, .repair_sack_sync, .fin_in_closing,
    .receive_mss_ok]

/-- `RowMatchesInc` across an advancing ACK with a pending FIN through `rowMatchesInc_frame`:
the step keeps the parts outside `advReactChanged` (the equalities given) and the groups in
`advReactKept`; the fields outside `advReactCarried` are proved by the step. -/
theorem advReact_frame {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c final : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hb : HasFourTuple c.state → TcpLayerTopFrame.RowBounds c)
    (state : final.state = c.state) (ends : final.ends = c.ends) (agreed : final.agreed = c.agreed)
    (repair : final.congestion.repair = c.congestion.repair) (settings : final.settings = c.settings)
    (nagle : final.nagle = c.nagle) (timeout : final.user_timeout_ms = c.user_timeout_ms)
    (keepAlive : final.keep_alive_ms = c.keep_alive_ms) (tos : final.tos = c.tos)
    (hop : final.hop_limit = c.hop_limit) (opened : final.opened = c.opened)
    (now : final.now = c.now) (iss : final.send.iss = c.send.iss)
    (fin : final.send.fin = c.send.fin) (max : final.send.max = c.send.max)
    (hlog : ∀ o ∈ advReactKept, o.Kept nm l inc l' sfx)
    (hrest : ∀ f : Fld, f ∉ advReactCarried → f.holds lwB lwE l' nm final (TcpLayerTopFrame.Inc.appendOwn inc sfx)) :
    RowMatchesInc lwB lwE l' nm final (TcpLayerTopFrame.Inc.appendOwn inc sfx) := by
  refine TcpLayerTopFrame.rowMatchesInc_frame hm hb advReactChanged ?_ advReactKept hlog
    fun f hf => hrest f ?_
  · intro p hp
    cases p
    all_goals first
      | exact (hp (by decide)).elim
      | simp only [TcpLayerTopFrame.Part.Same, state, ends, agreed, repair, settings, nagle,
          timeout, keepAlive, tos, hop, opened, now, iss, fin, max, Nat.le_refl, and_self]
  · cases f <;> first | decide | exact absurd hf (by decide)

/-- The advancing ACK whose native text stops before the retained FIN's
backing run produces a processed host receive with the exact pending row. -/
theorem goStep_adv_pending_fin {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c afterAck final : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {before : ReceiveState}
    {net : Network} {sacks : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {bytes : Slice U8} {bts : Bytes} {arv : Arrival} {m : RecvMore} {ce : Bool}
    {sg : arrive.Seg}
    {reply : arrive.Reply} {ack position textPosition : U64}
    (relation : TcpTopRel mem laws config key s l h)
    (hostReads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s at_ c)
    (record : cs (slotRecordId at_ c) = init ++ [inc])
    (rowMatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto before)
    (establishedRow : c.state = .Established)
    (clock : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (segment : SegRel sg arv.segment)
    (octets : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noRst : arv.segment.header.flags.rst = false) (noSyn : arv.segment.header.flags.syn = false)
    (noFin : arv.segment.header.flags.fin = false) (noUrg : arv.segment.header.flags.urg = false)
    (hasAck : arv.segment.header.flags.ack = true) (verdict : rxVerd c arv.segment = .accept)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (selected : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sacks sackLen ce = ok (reply, final))
    (selectedAck : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sacks sackLen = ok (.Go, afterAck))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (kept : TcpLayerArrive.KeptFin c) (freshFin : c.recv.fin = false)
    (liftedStart : seq.lift_seq c.recv.next sg.seq = ok position)
    (textStart : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (gap : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) (runsLaw laws) c sg textPosition)
    (wire : Received net bts (.accept arv.segment))
    (dispatched : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (ceForward : ce = true → arv.ce = true) (ceBack : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (sample : Option UInt32)
    (sampleOk : ∀ q value, sample = some value →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q sample) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        value = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (route : network inc.pair = some net)
    (ports : ∀ q, ConnectionPortsOk (inc.proto ++
      [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q sample)]))
    (localAddress : m.localAddress = net.localAddress)
    (returns : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (fits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address)
    (dispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (fresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (rs : List (Entry Msg)) (reactions : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) :
    let queue := boardSeqs (boardOf ((runsLaw laws).view final.early.rows) final.early.len) ++
      [UInt32.ofNat c.recv_cold.early_fin.val]
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) queue sample
    let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
    let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    let sampleMatchesNative : Prop := (∀ tv : U32, conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    let karnClearEvidence : Prop := (final.agreed.stamps = .Off → final.karn.active = false → c.karn.active = true →
        c.karn.seq.val ≤ ack.val ∨ ∃ (j t : Nat) (position : UInt32),
          es[j]? = some (.lossDetected t position))
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) x m optRtt none optCong emitCwndRed →
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt none optCong emitCwndRed) rs →
    reply = .None ∧ final.state = .Established ∧ final.recv.fin = false ∧
    final.recv_cold.early_fin = c.recv_cold.early_fin ∧ TcpLayerArrive.KeptFin final ∧
    (∃ held ∈ boardOf ((runsLaw laws).view final.early.rows) final.early.len,
      held.2 = final.recv_cold.early_fin.val) ∧
    TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry (bufLaw laws) (runsLaw laws) c final ∧
    TcpLayerTopDataGeneralGoHost.SlotSenderGeometry laws config final ∧
    TcpLayerTopDataGeneralGoAdvTail.OpenTailSettingsFrame c final ∧
    (∃ (sacks : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
        (afterAck : conn.Conn Bf Rn),
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sacks sackLen = ok (.Go, afterAck) ∧
      TcpLayerTopDataGeneralGoHost.ackView final = TcpLayerTopDataGeneralGoHost.ackView afterAck ∧
      final.send_cold = afterAck.send_cold ∧ final.agreed = afterAck.agreed ∧
      final.has_rx_ack_window = afterAck.has_rx_ack_window ∧
      final.last_rx_ack_window = afterAck.last_rx_ack_window) ∧
    EstablishedRowFacts laws config key final ∧
    EstablishedIdleFacts final ∧
    TcpLayerTopCloseArriveAckSpec.AckRttObservation mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg.stamps ack final.rtt env.rtt_valid ∧
    (1000 ≤ final.rtt.rto.val ∧ final.rtt.rto.val ≤ 60000) ∧
    TcpLayerTopCloseArriveUnaSpec.AdvanceUnaTimers c final ack
      ((match c.agreed.ecn with | .Off => false | .On => true) &&
        ((sg.flags &&& arrive.ECE) != 0#u8)) ∧
    (final.timers.retransmit ≠ seq.FAR →
      ∃ armed, armed ≤ final.now.val ∧
        min (armed + max 1000 final.rtt.rto.val) seq.FAR.val ≤ final.timers.retransmit.val) ∧
    (final.timers.persist ≠ seq.FAR →
      ∃ armed, armed ≤ final.now.val ∧ min (armed + 1) seq.FAR.val ≤ final.timers.persist.val) ∧
    PersistWake s.clock final ∧
    final.timers.time_wait = seq.FAR ∧ final.incarnation.tw_at_far = false ∧
    (1000 ≤ final.rtt_config.minimum.val ∧
      final.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
          maximum := some 60000#u64 }) ∧
    final.reopen.from_tw = false ∧
    (final.send.window = 0#u64 → final.retrans.probe_since = seq.FAR) ∧
    Fld.settings_reads.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.settings_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.tw_retransmit_clear.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    final.ack_owed = true ∧ final.owes = true ∧ ColdMaskSound final ∧
    RowReadyOrDeferred final ∧
    (∀ t0, earliestOutstanding inc'.agreed inc'.proto = some t0 →
      final.send.una.val < final.send.max.val ∧
      (RowReadyOrDeferred final ∨ final.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 final.rtt.rto.val)) ∧
    Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.ack_timer_unacked.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val ∧
    Fld.written_eq.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.send_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.sent_before.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.rx_ack_window_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    (∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l') →
      g.val ≤ final.generation.val) ∧
    Fld.in_names.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.pair_eq.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.phase_eq.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.not_ended.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.not_awaiting_rst.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.not_pending_abort.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.no_abort_call.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.no_owed_rst.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.listening_eq.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.fin_called_iff.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.fin_sent_iff.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.sent_le_now.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.receive_mss_ok.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.our_syns_ws.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.agreed_scaling_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.agreed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.path_room.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.live_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.state_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
    needsAck inc.agreed inc.proto x = true ∧
    RcvSyncAt (runsLaw laws) final inc'.agreed inc'.proto ∧
    RecvBufAt (bufLaw laws) final inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length ∧
    RecvEarlyAt (bufLaw laws) (runsLaw laws) final inc'.agreed inc'.proto ∧
    RxUrgentAt final inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length ∧
    Fld.rx_urgent_floor.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
    NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log) inc'.start.isReopened ∧
    (sampleMatchesNative →
      (∀ e ∈ rs, e.isRtt = false) →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
      Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
      Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp final.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) ∧
    (sampleMatchesNative →
      karnClearEvidence →
      Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc') ∧
    (PendingFinObservers (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' →
      sampleMatchesNative → (∀ e ∈ rs, e.isRtt = false) →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      karnClearEvidence →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc') ∧
    (s.clock.val ≤ s'.clock.val → final.now.val ≤ s'.clock.val →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' → TcpLayerTopRowRecovery.RtoEst final inc' →
      ProcRowOk mem laws config key s' l' at_ final inc' ∧
      ProcOut mem laws config key s' cs l ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c final init inc x m rest inc' none) ∧
    (ProcRowOk mem laws config key s' l' at_ final inc' → TcpLayerTopRowRecovery.RtoEst final inc' →
      ProcOut mem laws config key s' cs l ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c final init inc x m rest inc' none) := by
  intro queue x es rest inc' l' sampleMatchesNative karnClearEvidence receiveReactions trace
  have connected : HasFourTuple c.state := by rw [establishedRow]; trivial
  have slotWf := rows.slot_wf at_ c slot
  obtain ⟨-, -, -, -, -, -, -, -, sendShift, receiveShift, irsLower, irsNext, _, recvSpan, scaledSpan,
    edge, _, _, oldFloor, oldCap, oldKeepClock, oldUnaClock, oldOutstanding, oldHeard, _, _, oldFin,
    room, oldProbeClock, witnessActive⟩ :=
    slotWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 connected
  have synAcked : c.send.iss.val < c.send.una.val := by
    apply Nat.lt_of_le_of_ne env.iss_le_una
    intro same
    rcases (rows.syn_una_iss_sync at_ c slot connected).2 (UScalar.eq_of_val_eq same.symm) with
      h | h | h | h <;> rw [establishedRow] at h <;> cases h
  have establishedHistory : established inc.agreed inc.proto = true := by
    have same := (rowMatch.snd_sync connected (synAcked.trans_le env.una_le_max)).2.2.2.1
    unfold established
    rw [env.peer_syn, same, decide_eq_true synAcked]
    rfl
  have member : inc ∈ cs (slotRecordId at_ c) := by rw [record]; simp
  obtain ⟨readNet, read, _, history⟩ := (hostReads.1 (slotRecordId at_ c) rowMatch.in_names).2.2.2.2.2.2.2.2 inc member
  rw [route] at read
  obtain rfl := Option.some.inj read
  obtain ⟨una, quiet, finalState,
    pending, marker, short, backed, reports, native, ackOwed, owes, mask, counted, bytesRead,
    receive, _, _, _, _, needs, processed⟩ :=
    TcpLayerTopDataGeneralGoTextOpen.advancing_ack_receives_pending_fin
      (bufLaw laws) (runsLaw laws) config.receive_bytes key net env rowMatch history.2.2.2.2.1
      establishedRow establishedHistory segment octets noRst noSyn noFin noUrg hasAck verdict stamp
      checks selected selectedAck liftAck advancing sent slotWf.1 slotWf.2.2.2.2.2.2.2.1 room kept
      (by omega) freshFin liftedStart textStart inOrder newText fit gap wire dispatched ceForward ceBack
      sample sampleOk
  have reacts : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e :=
    adv_reactEntry x.t optRtt none optCong emitCwndRed rs reactions
  obtain ⟨sync, buffer, early, urgent, urgentFloor⟩ := processed m es
    (fun e found => TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (reacts e found))
    (fun e found r m' same => by
      rcases reacts e found with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
        cases same)
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by constructor <;> intro impossible <;> cases impossible
  obtain ⟨clear, out⟩ := go_adv_no_urgent_procOut relation hostReads rows slot record rowMatch env
    establishedRow finalState native reports clock rfl receive rfl noSyn noUrg challenge route (ports queue)
    localAddress returns fits dispatch fresh optRtt optCong emitCwndRed receiveReactions rs reactions trace
  have geometry := TcpLayerTopDataGeneralGoTextOpen.pending_fin_receive_geometry
    (bufLaw laws) (runsLaw laws) kept short room bytesRead
  have selectedOpen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sacks sackLen ce = ok (.None, final) := by
    rw [← quiet]
    exact selected
  have noUrgBit := TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags)
    (segment.flags ▸ noUrg)
  obtain ⟨retransmit, _, _, wake, finalSend, tailNow, _, rtt, _, retrans, outstandingSince, reopen,
    tailIdle, tailKeepAlive, tailTimeout, tailAgreed, sendCold, ackView, karnTail, ackState, rowSettings, idleOff, idleOn,
    tailHasAckWindow, tailLastAckWindow⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep (bufLaw laws) (runsLaw laws) env rowMatch slotWf.1
      slotWf.2.2.2.2.2.2.2.1 room (kept.1.trans kept.2.le) (by omega)
      segment noRst noSyn hasAck selectedAck selectedOpen (Or.inl establishedRow) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established establishedRow) freshFin
      (Or.inr (Or.inl ⟨kept, noUrgBit, position, textPosition, liftedStart, textStart, inOrder,
        newText, gap⟩))
      noFin verdict fit
  -- a partial ACK keeps the retransmission timer armed (RFC 6298 5.3)
  rw [establishedRow] at ackState
  have armedOf : ack.val < c.send.max.val → TcpLayerTopCloseArriveAckSpec.AckRtoArmed c final :=
    fun remaining => TcpLayerTopDataGeneralGoHost.go_slice_advancing_retransmit_armed_geometry
      (bufLaw laws) (runsLaw laws) env rowMatch slotWf.1
      slotWf.2.2.2.2.2.2.2.1 room (kept.1.trans kept.2.le) (by omega)
      segment noRst noSyn hasAck selectedAck selectedOpen establishedRow freshFin
      (Or.inr (Or.inl ⟨kept, noUrgBit, position, textPosition, liftedStart, textStart, inOrder,
        newText, gap⟩))
      noFin verdict fit liftAck advancing remaining
  obtain ⟨sender, sendIss, sendFin⟩ := TcpLayerTopDataGeneralGoHost.go_ack_slot_rest rows slot env selectedAck
    (Or.inl establishedRow) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established establishedRow) ackView rtt
  have keptFinal : TcpLayerArrive.KeptFin final := by
    change final.recv.next.val ≤ final.recv_cold.early_fin.val ∧
      final.recv_cold.early_fin.val < final.recv.edge.val
    rw [marker, geometry.edge]
    exact ⟨short.le, kept.2⟩
  have backing : ∃ held ∈ boardOf ((runsLaw laws).view final.early.rows) final.early.len,
      held.2 = final.recv_cold.early_fin.val := by
    rw [marker]
    exact backed
  have countValue : final.recv.unacknowledged.val = min (c.recv.unacknowledged.val + 1) U8.max := by
    rw [counted]
    exact TcpLayerTopDataGeneralGo.sat_add_u8_val _ _
  have notSynSent : c.state ≠ .SynSent := by rw [establishedRow]; intro impossible; cases impossible
  have allowance := TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react
    (l' := l') (nm' := slotRecordId at_ final) (c' := final) (inc' := inc') rowMatch connected notSynSent
    (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj reacts)
    (TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es) rfl rfl
    (by rw [countValue]; exact Nat.min_le_left _ _)
  have unacked : Fld.ack_timer_unacked.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    intro _ _ _
    rw [countValue]
    exact Nat.lt_min.mpr ⟨Nat.zero_lt_succ _, by rw [U8.max_eq]; decide⟩
  have shift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hostReads (Or.inl establishedRow)
    (by rw [record]; simp) rowMatch synAcked env.una_le_max
  have sndSync : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    intro linked sends
    have same := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) (x := x)
      (bufLaw laws) (runsLaw laws) env rowMatch (Or.inl establishedRow) synAcked shift segment
      noSyn hasAck rfl rfl selectedAck finalSend linked sends
    dsimp only [Fld.holds]
    rw [show sndState inc'.agreed inc'.proto = _ from
      TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es reacts,
      show peerSyn inc'.proto = _ from
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es reacts]
    exact same
  obtain ⟨written, sendBuffer⟩ := TcpLayerTopDataGeneralGoHost.advancing_ack_send_fields
    (l' := l') (nm' := slotRecordId at_ final) (x := x) (m := m)
    (bufLaw laws) (runsLaw laws) env rowMatch establishedRow selectedAck liftAck advancing ackView
    reacts (rows.send_max_le_buf at_ c slot connected) oldFin
  have sentBefore : Fld.sent_before.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    have follows := TcpLayerTopDataGeneralGoHost.advancing_ack_sent_before
      (l' := l') (nm' := slotRecordId at_ final) (x := x) (m := m)
      (bufLaw laws) (runsLaw laws) history env rowMatch establishedRow synAcked shift segment
      noSyn hasAck rfl rfl selectedAck liftAck advancing ackView oldFin
    intro four y lower upper
    have seen := follows four y lower upper
    have cwnd := TcpLayerTopDataGeneralGoAdvRow.cwnd_list
      (fun p => sentBefore inc.agreed p (UInt32.ofNat y))
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t
        ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (UInt32.ofNat y))
      (inc.proto ++ [.received x]) (proj es) (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj reacts)
    have oneReceive : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m []]
      exact List.append_nil _
    rw [oneReceive, show (procInc inc [Entry.received x m]).agreed = inc.agreed from rfl] at seen
    rw [show inc'.proto = _ from TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es,
      show inc'.agreed = inc.agreed from rfl, cwnd]
    exact seen
  have oldLive : c.state ≠ .Closed := by
    rw [establishedRow]
    intro impossible
    cases impossible
  have finalUna : final.send.una = ack := by rw [finalSend]; exact una
  have stateFacts : EstablishedRowFacts laws config key final := by
    refine ⟨rowSettings.reset.trans (rows.live_no_reset at_ c slot oldLive), ?_, ?_, ?_,
      ?_, rowSettings.syn_retry_limit.trans (rows.retrans_limits_wf at_ c slot), ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [reports]
      exact rows.live_no_close_report at_ c slot oldLive
    · rw [sendFin]
      exact rows.est_fin_none at_ c slot establishedRow
    · rw [finalUna, sendIss]
      exact synAcked.trans advancing
    · rw [geometry.receive_capacity]
      exact rows.rx_shift_eq at_ c slot
    · dsimp only
      rw [rowSettings.ends, rowSettings.timestamp_offset]
      exact rows.ts_offset_sync at_ c slot connected
    · have oldShift := rows.receive_shift_sync at_ c slot connected
      rw [establishedRow] at oldShift
      rw [rowSettings.agreed]
      cases scaled : c.agreed.scaling <;> rw [scaled] at oldShift <;> exact oldShift
    · obtain ⟨_, _, _, positive⟩ := witnessActive
      rw [rowSettings.generation]
      exact positive
    · rw [geometry.receive_capacity]
      exact slotWf.2.2.1
    · rw [geometry.early_capacity]
      exact slotWf.2.2.2.2.1
    · rw [rowSettings.agreed]; exact sendShift
    · rw [rowSettings.agreed]; exact receiveShift
    · rw [geometry.irs]; exact irsLower
    · rw [geometry.irs]; exact irsNext.trans geometry.progresses
    · rw [geometry.edge]
      exact (Nat.sub_le_sub_left geometry.progresses _).trans recvSpan
    · rw [geometry.edge, rowSettings.agreed]
      exact (Nat.sub_le_sub_left geometry.progresses _).trans scaledSpan
    · rw [geometry.edge]; exact edge
  have settingsReads : Fld.settings_reads.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    rw [show entries inc'.log = _ from TcpLayerTopDataGeneralGoLog.procInc_entries inc (Entry.received x m :: es)]
    apply settingsReads_of_append _ rowSettings.settings rowMatch.settings_reads
    intro entry found
    rcases List.mem_cons.mp found with rfl | found
    · rfl
    rcases reacts entry found with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have timeWaitClear : Fld.tw_retransmit_clear.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    intro impossible
    rw [finalState] at impossible
    cases impossible
  obtain ⟨_, afterNow, _, _, finalMax, _, _, _, _, _, observation⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback
      (bufLaw laws) (runsLaw laws) env establishedRow selectedAck liftAck advancing ackView
  have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg.stamps ack final.rtt env.rtt_valid := by
    rw [rtt]
    exact (observation synAcked).2
  obtain ⟨witness, _, witnessRows, notBefore, _⟩ := relation.witness
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, witnessInc, witnessLast, witnessMatch, _⟩ :=
    (witnessRows.slot_wf at_ c slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 connected
  have activeWitness : ActiveRowInc mem laws s witness l at_ c witnessInc :=
    ⟨slot, oldLive, witnessLast, witnessMatch⟩
  obtain ⟨persist, persistWake, timeWait, farFlag, _, finalNow, configEq, ackIdle, ackUrgent, hasAckWindow, lastAckWindow⟩ :=
    TcpLayerTopDataGeneralGoHost.go_ack_persist_wake (bufLaw laws) (runsLaw laws) env
      selectedAck (Or.inl establishedRow) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established establishedRow) (finalState.trans establishedRow.symm) ackView tailNow (congrArg conn.Agreed.stamps tailAgreed)
      s.clock (notBefore.persist_at_una at_ c witnessInc activeWitness)
  have persistFloor : final.timers.persist ≠ seq.FAR →
      ∃ armed, armed ≤ final.now.val ∧ min (armed + 1) seq.FAR.val ≤ final.timers.persist.val := by
    intro finite
    have kept := persist.resolve_right finite
    have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (kept.trans far)
    obtain ⟨armed, before, floor⟩ := notBefore.persist_floor at_ c witnessInc activeWitness oldFinite
    exact ⟨armed, by rw [finalNow]; exact before, by rw [kept]; exact floor⟩
  have oldNotTimeWait : c.state ≠ .TimeWait := by rw [establishedRow]; intro impossible; cases impossible
  obtain ⟨oldTimeWait, oldFarFlag⟩ := notBefore.time_wait_only at_ c slot oldNotTimeWait
  have minRtt := notBefore.rtt_min_floor at_ c slot
  have rtoRange := TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg)
    observed (notBefore.rtt_min_floor at_ c slot).2 oldFloor oldCap
  have nativeFlight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ackTimers, ackIdleOff, leftTimeWait, probe⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_advancing_timers _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sacks sackLen ack env.cold env.send_buf env.sacked
      env.iss_lo (env.iss_le_una.trans_lt (env.una_le_max.trans_lt env.max_lim))
      env.iss_le_una env.una_le_max env.max_lim.le (env.una_le_max.trans_lt env.max_lim)
      env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded nativeFlight
      afterAck establishedRow synAcked advancing sent liftAck selectedAck
  have ackRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨(Nat.sub_le _ _).trans advancing.le, sent⟩
  obtain ⟨step, ackRow, selectedHold, holdSource⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_hold_source _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sacks sackLen ack liftAck ackRange env.state
      env.cold env.send_buf env.sacked env.iss_lo
      (env.iss_le_una.trans_lt (env.una_le_max.trans_lt env.max_lim))
      env.iss_le_una env.una_le_max env.max_lim.le (env.una_le_max.trans_lt env.max_lim)
      env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded nativeFlight
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (selectedAck.symm.trans selectedHold))
  have finalRto : TcpLayerTopCloseSpec.connRtoU64 final = TcpLayerTopCloseSpec.connRtoU64 afterAck := by
    unfold TcpLayerTopCloseSpec.connRtoU64
    rw [rtt]
  have finalTimers : TcpLayerTopCloseArriveUnaSpec.AdvanceUnaTimers c final ack
      ((match c.agreed.ecn with | .Off => false | .On => true) && ((sg.flags &&& arrive.ECE) != 0#u8)) := by
    unfold TcpLayerTopCloseArriveUnaSpec.AdvanceUnaTimers
    rw [show final.incarnation.retrans = afterAck.incarnation.retrans from retrans,
      show final.incarnation.outstanding_since = afterAck.incarnation.outstanding_since from outstandingSince,
      show final.incarnation.timers.retransmit = afterAck.incarnation.timers.retransmit from retransmit,
      show final.incarnation.send_cold = afterAck.incarnation.send_cold from sendCold, finalRto]
    exact ackTimers
  have rtoFloor : final.timers.retransmit ≠ seq.FAR →
      ∃ armed, armed ≤ final.now.val ∧
        min (armed + max 1000 final.rtt.rto.val) seq.FAR.val ≤ final.timers.retransmit.val := by
    intro finite
    have deadline : (core.num.U64.saturating_add final.now
        (TcpLayerTopCloseSpec.connRtoU64 final)).val ≤ final.timers.retransmit.val := by
      rcases finalTimers.2.2.2.1 with off | running | ⟨full, noEcho, hold, _⟩
      · exact (finite off).elim
      · rw [tailNow, afterNow]
        exact running
      · rw [tailNow, finalRto, retransmit]
        exact TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_full_held_deadline _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg sacks sackLen ack ⟨by omega, sent⟩
          env.cold env.send_buf env.sacked env.iss_lo
          (env.iss_le_una.trans_lt (env.una_le_max.trans_lt env.max_lim))
          env.iss_le_una env.una_le_max env.max_lim.le (env.una_le_max.trans_lt env.max_lim)
          env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded nativeFlight
          afterAck establishedRow synAcked advancing full liftAck selectedAck (Or.inl ⟨noEcho, hold⟩)
    refine ⟨final.now.val, le_rfl, ?_⟩
    rw [core.num.U64.saturating_add_val_eq,
      TcpLayerTopDataGeneralGo.connRtoU64_val_far] at deadline
    have far : seq.FAR.val = 18446744073709551615 := by
      simp [seq.FAR, core.num.U64.MAX, U64.rMax]
    have uintMax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      simp [U64.max, U64.numBits]
    rw [uintMax, far] at deadline
    rw [far, max_eq_right rtoRange.1]
    omega
  have idleFacts : EstablishedIdleFacts final := by
    have keepAlive := tailKeepAlive.trans ackIdle.keep_alive_ms
    have timeout := tailTimeout.trans ackIdle.user_timeout_ms
    have idle := tailIdle.trans ackIdle.idle
    have oldKeepAlive := slotWf.2.2.2.2.2.2.2.2.2.2.1
    have oldTimeout := slotWf.2.2.2.2.2.2.2.2.2.2.2.1
    have oldIdle := slotWf.2.2.2.2.2.2.2.2.2.2.2.2.1
    have unaClock : final.retrans.una_since.val ≤ final.now.val := by
      change final.incarnation.retrans.una_since.val ≤ _
      rw [finalNow]
      rcases finalTimers.1 with held | restarted
      · rw [held]; exact oldUnaClock
      · rw [restarted]
    have outstanding : final.outstanding_since.val ≤ final.now.val := by
      change final.incarnation.outstanding_since.val ≤ _
      rw [finalNow]
      rcases finalTimers.2.2.1 with held | restarted
      · rw [held]; exact oldOutstanding
      · rw [restarted]
    have probeClock : final.retrans.probe_since = seq.FAR ∨
        final.retrans.probe_since.val ≤ final.now.val := by
      change final.incarnation.retrans.probe_since = seq.FAR ∨
        final.incarnation.retrans.probe_since.val ≤ _
      rw [finalNow]
      rcases finalTimers.2.1 with held | cleared
      · rw [held]; exact oldProbeClock
      · exact Or.inl cleared
    have wakeExact := wake.elim id (fun same =>
      by
        rw [same]
        exact ackIdle.wake.elim id (fun same => by rw [same]; exact notBefore.timers_wake_eq at_ c slot))
    have keepAliveBound : final.keep_alive_ms = seq.FAR ∨
        (1 ≤ final.keep_alive_ms.val ∧ final.keep_alive_ms.val ≤ seq.FAR.val / 4) := by
      rw [keepAlive]; exact oldKeepAlive
    have timeoutBound : final.user_timeout_ms = seq.FAR ∨
        (1 ≤ final.user_timeout_ms.val ∧ final.user_timeout_ms.val ≤ seq.FAR.val / 4) := by
      rw [timeout]; exact oldTimeout
    have idleBound : final.idle = .Off ↔ final.keep_alive_ms = seq.FAR ∧ final.user_timeout_ms = seq.FAR := by
      rw [idle, keepAlive, timeout]; exact oldIdle
    cases beforeIdle : c.idle with
    | Off =>
      obtain ⟨idleTimer, keepAt, timeoutAt, owed, keepFrom, heard⟩ := idleOff (ackIdle.idle.trans beforeIdle)
      obtain ⟨ackTimer, ackKeepAt, ackTimeoutAt⟩ := ackIdleOff beforeIdle
      obtain ⟨minimum, _, off, _⟩ := notBefore.idle_deadlines_exact at_ c slot
      obtain ⟨keepFar, timeoutFar, noOwed⟩ := off beforeIdle
      have finalKeepAt := keepAt.trans (ackKeepAt.trans keepFar)
      have finalTimeoutAt := timeoutAt.trans (ackTimeoutAt.trans timeoutFar)
      have finalNoOwed := owed.trans (ackIdle.keep_alive_owed.trans noOwed)
      have offTimer : final.timers.idle = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [idleTimer, ackTimer, minimum, keepFar, timeoutFar, Nat.min_self]
      exact ⟨keepAliveBound, timeoutBound, idleBound,
        by rw [keepFrom, ackIdle.keep_alive_from, finalNow]; exact oldKeepClock,
        unaClock, outstanding,
        by rw [heard, ackIdle.last_heard, finalNow]; exact oldHeard,
        probeClock, fun finite => (finite finalTimeoutAt).elim, fun finite => (finite offTimer).elim,
        ⟨by rw [offTimer, finalKeepAt, finalTimeoutAt, Nat.min_self],
          fun _ => finalNoOwed, fun _ => ⟨finalKeepAt, finalTimeoutAt, finalNoOwed⟩,
          fun on => by rw [idle, beforeIdle] at on; cases on⟩, wakeExact⟩
    | On =>
      obtain ⟨owed, keepFrom, heard, fields⟩ := idleOn (ackIdle.idle.trans beforeIdle)
        (by rw [ackIdle.keep_alive_ms]; exact oldKeepAlive)
        (by rw [ackIdle.user_timeout_ms]; exact oldTimeout)
        (by rw [ackIdle.keep_alive_ms, ackIdle.user_timeout_ms]
            intro both
            rw [oldIdle.mpr both] at beforeIdle
            cases beforeIdle)
        (by rw [← finalSend]; exact stateFacts.syn_acked.le)
        (by rw [← outstandingSince, ← tailNow]; exact outstanding)
      exact ⟨keepAliveBound, timeoutBound, idleBound, by rw [keepFrom, tailNow],
        unaClock, outstanding, by rw [heard, tailNow], probeClock, fields.ut_valid, fields.idle_pos,
        ⟨fields.idle_min, fun _ => owed,
          (fun off => by rw [idle, beforeIdle] at off; cases off),
          fun _ => ⟨fields.ka_exact, fields.ut_exact⟩⟩, wakeExact⟩
  have finalProbe : final.send.window = 0#u64 → final.retrans.probe_since = seq.FAR := by
    rw [finalSend, retrans]
    exact probe
  have four : HasFourTuple final.state := by rw [finalState]; trivial
  have enough : final.send.iss.val < final.send.max.val := by
    rw [sendIss, finalMax]
    exact synAcked.trans_le env.una_le_max
  have oldSends := TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt rowMatch connected
    (synAcked.trans_le env.una_le_max)
  have newSends := sndSync four enough
  have receiveUna : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat ack.val := by
    have updated := newSends.2.1
    change (sndState (procInc inc (Entry.received x m :: es)).agreed _).una = _ at updated
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es reacts, finalUna] at updated
    have oneReceive : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m []]
      exact List.append_nil _
    rw [oneReceive, show (procInc inc [Entry.received x m]).agreed = inc.agreed from rfl] at updated
    exact updated
  have retransSync : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    by_cases remainsOutstanding : ack.val < c.send.max.val
    · have moved : ((sndState inc.agreed inc.proto).una !=
          (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
        rw [oldSends.2.1, receiveUna]
        exact TcpLayerTopDataGeneralGoAdvRow.ofNat32_bne advancing
          (TcpLayerTopDataGeneralGoAdvRow.ack_sub_lt sent env.flight_le)
      obtain ⟨since, r1, firstOutstanding⟩ := finalTimers.2.2.2.2.1 remainsOutstanding
      have keepsOutstanding : final.idle = .On → final.outstanding_since = final.retrans.una_since := by
        intro active
        rw [show final.retrans.una_since = c.now from since]
        exact firstOutstanding ((tailIdle.trans ackIdle.idle).symm.trans active)
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync reacts sndSync moved stateFacts.syn_acked
        (by rw [finalUna, finalMax]; exact TcpLayerTopDataGeneralGoAdvRow.flight_after advancing env.flight_le)
        (by rw [finalState]; nofun) hasAck rfl (congrArg UScalar.val since) r1 keepsOutstanding finalProbe
    · intro _ stillOutstanding
      rw [finalUna, finalMax] at stillOutstanding
      exact (remainsOutstanding stillOutstanding).elim
  have urgentSync : Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    have oldSendFin := rows.est_fin_none at_ c slot establishedRow
    exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync history rowMatch connected
      (Or.inl oldSendFin) env.iss_le_una env.una_le_max env.flight_le
      (rows.send_max_le_buf at_ c slot connected) synAcked advancing sent receiveUna reacts
      sendIss (by rw [sendCold]; exact ackUrgent) finalTimers.2.2.2.2.2
  have ackWindowSync : Fld.rx_ack_window_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' :=
    TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go reacts rfl hasAck
      (tailHasAckWindow.trans hasAckWindow) (tailLastAckWindow.trans lastAckWindow) segment.window
  have generation : ∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l') →
      g.val ≤ final.generation.val := by
    intro g logged
    rw [rowSettings.generation]
    rw [show l' = l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest from rfl,
      toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append] at logged
    rcases logged with older | current
    · exact rows.gen_mono at_ c g slot older
    · have named : tcpNameId { row := at_, generation := g } = slotRecordId at_ c := by
        simp only [toHostLog, procEv, names, List.mem_cons] at current
        rcases current with received | later
        · exact received
        · rw [show toHostLog rest = es.map (fun e => HostEv.conn (slotRecordId at_ c) (reactTag e)) from
            toHostLog_advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs] at later
          exact TcpLayerTopDataGeneralGoAdvRow.names_react _ es _ later
      have same := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj named)
      change g = c.generation at same
      rw [same]
  have named : Fld.in_names.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds, slotRecordId]
    rw [rowSettings.generation, show l' = l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest from rfl,
      toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    exact Or.inl rowMatch.in_names
  have pair : Fld.pair_eq.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' := by
    intro _
    change endsToPair final.ends = inc.pair
    rw [rowSettings.ends]
    exact rowMatch.pair_eq connected
  have protoAfter : inc'.proto = inc.proto ++ [.received x] ++ proj es :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es
  have entriesAfter : entries inc'.log = entries inc.log ++ [Entry.received x m] ++ es := by
    rw [show entries inc'.log = _ from TcpLayerTopDataGeneralGoLog.procInc_entries inc (Entry.received x m :: es)]
    simp
  have agreedAfter : inc'.agreed = inc.agreed := rfl
  have quietProtocol := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj reacts
  have phaseBefore : phase inc.agreed inc.proto = .synchronized := by
    rw [rowMatch.phase_eq]
    unfold rowPhase
    rw [establishedRow]
  have establishedAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have acked := ((Bool.and_eq_true _ _).mp establishedHistory).2
    obtain ⟨peer, peerBefore⟩ := Option.isSome_iff_exists.mp env.peer_syn
    unfold established
    rw [TcpProtoSpec.Handshake.peerSyn_append peerBefore,
      TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ acked]
    rfl
  have phaseReceive : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized := by
    unfold phase
    simp [establishedAfter]
  have phaseSync : Fld.phase_eq.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    rw [agreedAfter, protoAfter, TcpLayerTopDataGeneralGoAdvRow.phase_cwnd _ _ _ quietProtocol, phaseReceive]
    unfold rowPhase
    rw [finalState]
  have observedReceive := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
    rfl verdict phaseBefore rowMatch.not_ended
  have notEnded : Fld.not_ended.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    rw [protoAfter, TcpLayerTopDataGeneralGoAdvRow.ended_cwnd _ _ quietProtocol]
    exact observedReceive.1
  have notAwaitingRst : Fld.not_awaiting_rst.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    rw [protoAfter, TcpLayerTopDataGeneralGoAdvRow.awaitingRstClose_cwnd _ _ quietProtocol]
    exact observedReceive.2.1
  have notPendingAbort : Fld.not_pending_abort.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    rw [agreedAfter, protoAfter]
    exact TcpLayerTopDataGeneralGoAdvRow.pendingAbort_rx_cwnd _ _ _ _ quietProtocol
  have noOwedRst : Fld.no_owed_rst.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    rw [agreedAfter, protoAfter, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ quietProtocol,
      observedReceive.2.2.2]
    exact rowMatch.no_owed_rst
  have burstEntries : ∀ e ∈ Entry.received x m :: es, TcpLayerTopDataGeneralGoLog.BurstEntry e := by
    intro e member
    rcases List.mem_cons.mp member with receives | later
    · exact Or.inl ⟨x, m, receives⟩
    · exact TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (reacts e later)
  have calls := TcpLayerTopDataGeneralGoLog.any_call_append_burst (entries inc.log)
    (Entry.received x m :: es) burstEntries
  have settingsSync : Fld.settings_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    have frame := rowSettings.user_settings
    simp only [receiveSettings, Prod.mk.injEq] at frame
    obtain ⟨nagle, algorithm, r2, timeout, keepAlive, reportsSetting, tos, hop, opened⟩ := frame
    exact (TcpLayerTopDataGeneralGoLog.go_log rowMatch burstEntries connected four
      (by simp [finalState]) (by simp [finalState]) nagle algorithm r2 timeout keepAlive
      reportsSetting tos hop opened (congrArg conn.Agreed.receive_mss rowSettings.agreed) sendFin).1
  have noAbort : Fld.no_abort_call.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    rw [show entries inc'.log = _ from TcpLayerTopDataGeneralGoLog.procInc_entries inc (Entry.received x m :: es),
      calls.2.1]
    exact rowMatch.no_abort_call
  have listening : Fld.listening_eq.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    have received := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m rfl noSyn rowMatch.not_ended).2.2.2.2.2.2.2.2.2.1
    rw [entriesAfter, TcpLayerTopDataGeneralGoAdvRow.listening_react _ _ reacts, received,
      rowMatch.listening_eq, establishedRow, finalState]
  have finCalled : Fld.fin_called_iff.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    intro _
    rw [sendFin, show entries inc'.log = _ from
      TcpLayerTopDataGeneralGoLog.procInc_entries inc (Entry.received x m :: es), calls.1]
    exact rowMatch.fin_called_iff connected
  obtain ⟨_, _, localFinAfter, bytesAfter, _⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) quietProtocol
  have finSent : Fld.fin_sent_iff.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    intro _
    change (∀ fin : U64, final.send.fin = .Sent fin → ourFinSeq inc'.proto = some (UInt32.ofNat fin.val)) ∧
      ((final.send.fin = .None ∨ final.send.fin = .Queued) → ourFinSeq inc'.proto = none)
    rw [sendFin, protoAfter, localFinAfter]
    exact rowMatch.fin_sent_iff connected
  have sentNow : Fld.sent_le_now.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    intro t bound
    rw [protoAfter, bytesAfter, bytesAfter, finalNow]
    exact rowMatch.sent_le_now t (finalNow ▸ bound)
  have receiveMss : Fld.receive_mss_ok.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    intro _
    rw [rowSettings.agreed]
    exact rowMatch.receive_mss_ok connected
  obtain ⟨peerSynFirst, peerSyns, crossing, localSyns, _, _⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x noSyn
  have crossingAfter := (TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ quietProtocol).trans crossing
  have peerSynsAfter := (TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed
    (inc.proto ++ [.received x]) (proj es) quietProtocol).2.2.2.2.2.2.2.2.1.trans peerSyns
  have localSynsAfter := (TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ quietProtocol).trans localSyns
  have synWindows : Fld.our_syns_ws.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    rw [protoAfter, crossingAfter, localSynsAfter]
    exact rowMatch.our_syns_ws
  have scalingSync : Fld.agreed_scaling_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    intro _ _
    rw [rowSettings.agreed, protoAfter, peerSynsAfter]
    exact rowMatch.agreed_scaling_sync connected notSynSent
  have sackSync : Fld.agreed_sack_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    intro _ _ _
    rw [rowSettings.agreed, protoAfter,
      TcpLayerTopDataGeneralGoAdvRow.cwnd_list TcpProtoSpec.peerSyn
        (fun p _ => TcpLayerTopInv.peerSyn_snoc_nonRx_keep p _ (fun _ h => by cases h)) _ _
        quietProtocol,
      peerSynFirst, localSynsAfter]
    exact rowMatch.agreed_sack_sync connected notSynSent
      (by rw [establishedRow]; intro impossible; cases impossible)
  have agreedSync : Fld.agreed_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    intro _ _
    have ackSeen := TcpLayerTopDataGeneralGoAdvRow.cwnd_list crossingAckSeen
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t
        ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (inc.proto ++ [.received x]) (proj es) quietProtocol
    rw [rowSettings.agreed, rowSettings.ends, agreedAfter, protoAfter]
    obtain ⟨mss, receiveShift, sendShift, timestamps, paws, settled⟩ :=
      rowMatch.agreed_sync connected notSynSent
    refine ⟨mss, receiveShift, sendShift, timestamps, paws, fun _ crossed => ?_⟩
    rw [crossingAfter] at crossed
    have oldOptions := settled establishedHistory crossed
    unfold crossingOptionsSettled at oldOptions ⊢
    rw [ackSeen, localSynsAfter, peerSynsAfter]
    rcases Bool.or_eq_true_iff.mp oldOptions with observed | unchanged
    · exact Bool.or_eq_true_iff.mpr
        (Or.inl (TcpLayerTopDataProcSnd.crossingAckSeen_mono_snoc_rx inc.proto x observed))
    · exact Bool.or_eq_true_iff.mpr (Or.inr unchanged)
  have pathRoom : Fld.path_room.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := by
    dsimp only [Fld.holds]
    rw [protoAfter]
    intro event found time mtu pathChange
    rcases List.mem_append.mp found with prior | reaction
    · rcases List.mem_append.mp prior with prior | received
      · exact rowMatch.path_room event prior time mtu pathChange
      · obtain rfl := List.mem_singleton.mp received
        rcases pathChange with impossible | impossible <;> cases impossible
    · obtain ⟨stamp, rfl⟩ := quietProtocol event reaction
      rcases pathChange with impossible | impossible <;> cases impossible
  have earlyAbove : Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := fun _ => geometry.early_above_next
  have live : Fld.live_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' := by
    intro _
    refine ⟨?_, fun impossible => by rw [finalState] at impossible; cases impossible⟩
    rw [entriesAfter, agreedAfter, show inc'.start = inc.start from rfl,
      TcpLayerTopDataGeneralGoAdvRow.connectionLive_react _ _ _ _ reacts,
      TcpLayerTopDataProcSnd.connectionLive_snoc_process_open inc.agreed (entries inc.log)
        x m inc.start.isReopened rfl phaseBefore phaseReceive rowMatch.not_ended]
    exact (rowMatch.live_sync connected).1
  have stateSync : Fld.state_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' := by
    obtain ⟨_, _, _, _, _, beforeFin, _⟩ := rowMatch.rcv_sync connected notSynSent
    rw [freshFin] at beforeFin
    obtain ⟨_, _, _, _, _, afterFin, _⟩ := sync
    obtain ⟨_, finFrame, _, _, _, _, _, _, _, waitFrame, closingFrame, lastFrame, localFinFrame⟩ :=
      TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
        (proj es) quietProtocol
    rw [pending, agreedAfter, protoAfter, finFrame] at afterFin
    have noneOfNotSome (value : Option UInt32) (absent : value.isSome = false) : value = none := by
      cases value with
      | none => rfl
      | some _ => cases absent
    have sameFin := (noneOfNotSome _ afterFin).trans (noneOfNotSome _ beforeFin).symm
    obtain ⟨localFin, last, wait, closing⟩ :=
      TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto x noSyn sameFin
    obtain ⟨_, _, oldLast, _⟩ := rowMatch.state_sync connected
    rw [establishedRow] at oldLast
    have localFinNone : ourFinSeq inc.proto = none :=
      (rowMatch.fin_sent_iff connected).2 (Or.inl (rows.est_fin_none at_ c slot establishedRow))
    dsimp only [Fld.holds]
    intro _
    rw [agreedAfter, protoAfter, finalState, waitFrame, closingFrame, lastFrame, localFinFrame,
      wait, closing, last, localFin, localFinNone, oldLast, beforeFin]
    simp
  have keptBacked : Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ final) final inc' := fun _ _ => backing
  have sendReady : RowReadyOrDeferred final := Or.inl owes
  have unackedArmed : ∀ t0, earliestOutstanding inc'.agreed inc'.proto = some t0 →
      final.send.una.val < final.send.max.val ∧
      (RowReadyOrDeferred final ∨ final.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 final.rtt.rto.val) := by
    intro t0 outstanding
    have four : HasFourTuple final.state := by rw [finalState]; trivial
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, unaNext, nextMax, _⟩ := sender
    have bounded := unaNext.trans nextMax
    have matched := sndSync four (stateFacts.syn_acked.trans_le bounded)
    refine ⟨?_, Or.inl sendReady⟩
    by_contra empty
    have equal : final.send.una.val = final.send.max.val := by omega
    simp only [earliestOutstanding] at outstanding
    rw [matched.2.1, matched.2.2.1, equal] at outstanding
    simp at outstanding
  have reopenClear : final.reopen.from_tw = false := by rw [reopen]; exact leftTimeWait
  have processedRow (clockProgress : s.clock.val ≤ s'.clock.val)
      (nowLe : final.now.val ≤ s'.clock.val)
      (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc') :
      ProcRowOk mem laws config key s' l' at_ final inc' := by
    obtain ⟨sackCapacity, sackBoard, delayedAck, challenge, window, maxWindow, tx, congestion, sendRing,
      sendCapacity, issRange, issUna, unaNext, nextMax, maxRange, flight, rttConfig, rttBound,
      localFin, sendSpace⟩ := sender
    exact {
      gen_mono := generation
      cold_mask_sound := mask
      live_no_reset := fun _ => stateFacts.no_reset
      live_no_close_report := fun _ => stateFacts.no_close_report
      est_fin_none := fun _ => stateFacts.send_fin_none
      est_recv_fin := fun _ => pending
      rx_shift_eq := stateFacts.receive_capacity_shift
      retrans_limits_wf := stateFacts.syn_retry_limit
      syn_una_iss_sync := fun _ => ⟨by simp [finalState], fun equal =>
        (stateFacts.syn_acked.ne (congrArg UScalar.val equal.symm)).elim⟩
      ts_offset_sync := fun _ => stateFacts.timestamp_offset
      receive_shift_sync := fun _ => by
        rw [finalState]
        have shift := stateFacts.receive_shift
        cases scaling : final.agreed.scaling <;> rw [scaling] at shift <;> exact shift
      pre_sync_clean := by simp [finalState]
      send_max_le_buf := fun _ => sendSpace
      slot_wf := ⟨geometry.ring, sendRing, stateFacts.receive_capacity, sendCapacity,
        stateFacts.early_capacity, sackCapacity, sackBoard, geometry.runs, delayedAck, challenge,
        idleFacts.keep_alive_ms, idleFacts.user_timeout_ms, idleFacts.idle_off,
        by simp [finalState], by simp [finalState],
        fun _ => ⟨issRange, issUna, unaNext, nextMax, maxRange, flight, window, maxWindow,
          stateFacts.send_shift_bound, stateFacts.receive_shift_bound, stateFacts.recv_irs_lower,
          stateFacts.recv_irs_le_next, geometry.next_le_edge, stateFacts.recv_span,
          stateFacts.recv_scaled_span, stateFacts.recv_edge_upper, rttConfig, rttBound,
          rtoRange.1, rtoRange.2, idleFacts.keep_alive_from, idleFacts.una_since, idleFacts.outstanding_since,
          idleFacts.last_heard, tx, congestion, localFin, geometry.room, idleFacts.probe_since,
          matched, stateFacts.generation_positive⟩⟩
      rto_floor := rtoFloor
      persist_floor := persistFloor
      persist_at_una := persistWake.clock_mono clockProgress
      time_wait_exact := by simp [finalState]
      time_wait_only := fun _ => ⟨timeWait.trans oldTimeWait, farFlag.trans oldFarFlag⟩
      user_timeout_valid := idleFacts.user_timeout_valid
      idle_positive_and_eligible := idleFacts.idle_positive
      idle_deadlines_exact := idleFacts.idle_deadlines
      rtt_min_floor := by rw [configEq]; exact minRtt
      timers_wake_eq := idleFacts.wake
      owed_conn_replies := fun _ => sendReady
      active_open_syn_due := by simp [finalState]
      ack_deadline_armed := fun _ _ _ _ _ => ⟨by simp [finalState], by simp [finalState],
        by simp [finalState], Or.inl ⟨ackOwed, owes⟩⟩
      ecn_hold_clock := by
        have ackClock := TcpLayerTopDataGeneralGo.ack_hold_source_at_host
          (holdSource (by rw [ackState]; exact conn.State.noConfusion)
            (by rw [ackState]; exact conn.State.noConfusion))
          (relation.clock_inv.row_ecn_hold_clock at_ c slot) connected oldNotTimeWait
          oldCap (by rw [← rtt]; exact rtoRange.2) clockProgress
          (by rw [← finalNow]; exact nowLe) (by rw [← tailNow]; exact nowLe)
        have sameHold : final.ecn.timer_hold = afterAck.ecn.timer_hold := by
          simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at ackView
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, held⟩ := ackView
          exact held
        exact ackClock.of_frame (finalState.trans ackState.symm)
          (fun held => sameHold.symm.trans held) retransmit le_rfl
      unacked_rto_armed := fun t active => by
        obtain ⟨outstanding, ready⟩ := unackedArmed t active
        exact ⟨outstanding, ready.imp id (fun alternative => alternative.imp id Or.inl)⟩
      unacked_retransmit_armed := fun outstanding => by
        have remaining : ack.val < c.send.max.val := by
          have h := outstanding
          rw [finalUna, finalMax] at h
          exact h
        exact (TcpLayerTopDataGeneralGo.ack_rto_armed_at_host (armedOf remaining)
          (relation.clock_inv.row_ecn_hold_clock at_ c slot) connected oldNotTimeWait oldCap
          clockProgress (by rw [← finalNow]; exact nowLe) nowLe).imp id Or.inl
      zwp_armed := fun _ _ _ => ⟨fun _ => Or.inl sendReady, fun _ => Or.inl sendReady⟩
      fin_queued_progress := fun _ => Or.inl sendReady
      fin_queued_ready := fun _ _ _ => sendReady
      unsent_progress := fun _ _ _ _ => Or.inl sendReady
      pending_reset_tracked := fun _ => owes
      pending_report_pullable := fun impossible => (impossible clear).elim
      from_tw_clear := reopenClear }
  have timeBound : ∀ ev ∈ toHostLog l, ∀ time, ev.time = some time → time ≤ c.now.val := by
    intro ev found time atTime
    have beforeNow := relation.clock_inv.host_time_le ev found time atTime
    have clockMono : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [relation.clock_inv.clock_eq]
      exact TcpLayerTopDataKept.latest_le_clock l now
    rw [clock]
    exact beforeNow.trans clockMono
  have oldEntryTime := TcpLayerTopRecoverable.entries_time_le_of_hostReads
    hostReads timeBound rowMatch.in_names inc member
  have karnSync (sampleMatches : sampleMatchesNative) (explained : karnClearEvidence) :
      Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' := by
    by_cases cleared : final.agreed.stamps = .Off ∧ final.karn.active = false ∧ c.karn.active = true
    · obtain ⟨noStamps, noMarker, oldMarker⟩ := cleared
      rcases explained noStamps noMarker oldMarker with covered | ⟨j, t, y, loss⟩
      · have oldStamps : c.agreed.stamps = .Off := by rw [← rowSettings.agreed]; exact noStamps
        obtain ⟨_, _, i, sent, more, _, entry, sendTime, _⟩ := (rowMatch.karn_sync connected).1 oldMarker
        have time : c.karn.sent_at.val ≤ c.now.val := by
          rw [← sendTime]
          exact oldEntryTime _ (List.mem_of_getElem? entry)
        obtain ⟨tv, timestamp, _⟩ :=
          TcpLayerTopCloseSpec.tx_tsval_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c
        have sampled := sampleMatches tv timestamp
        simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, oldStamps, oldMarker, covered, time,
          and_self, ↓reduceIte, Option.map_some] at sampled
        have recorded : ∃ delay, es[0]? = some (.rtt x.t delay) := by
          change ∃ delay, (burstEs x.t optRtt none optCong emitCwndRed ++ rs)[0]? = _
          rw [burstEs_append, sampled]
          exact ⟨_, rfl⟩
        obtain ⟨delay, atZero⟩ := recorded
        exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
          noMarker reacts atZero
      · exact karn_cleared_by_loss_reaction (bufLaw laws) (runsLaw laws) noMarker reacts loss
    · have identity : slotRecordId at_ final = slotRecordId at_ c := by
        unfold slotRecordId
        rw [rowSettings.generation]
      rw [identity]
      apply TcpLayerTopDataGeneralGo.advancing_ack_karn_received (bufLaw laws) (runsLaw laws)
        rowMatch connected (observation synAcked).1 karnTail (congrArg UScalar.val finalUna)
        advancing.le finalMax (congrArg conn.Agreed.stamps rowSettings.agreed)
      · intro off inactive
        cases old : c.karn.active
        · rfl
        · exact (cleared ⟨off, inactive, old⟩).elim
      · exact reacts
  have rttSync (sampleMatches : sampleMatchesNative) (noMoreSamples : ∀ e ∈ rs, e.isRtt = false)
      (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate) :
      Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
      Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
      Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp final.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
    obtain ⟨tv, timestamp, _⟩ :=
      TcpLayerTopCloseSpec.tx_tsval_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c
    let suffix := tailEs x.t optCong emitCwndRed rs
    have split : es = optEntry optRtt (Entry.rtt x.t) ++ suffix := by
      change burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
      rw [burstEs_append]
      simp [optEntry, suffix]
    have suffixReacts : ∀ e ∈ suffix, TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
      intro e found
      apply reacts e
      rw [split]
      exact List.mem_append_right _ found
    have suffixNoRtt : ∀ e ∈ suffix, e.isRtt = false := by
      simpa only [optEntry, List.nil_append] using
        tail_noRtt x.t none optCong emitCwndRed rs noMoreSamples
    rw [show inc' = procInc inc (Entry.received x m :: es) from rfl, split]
    have estimate := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
      (l' := l') (nm' := slotRecordId at_ final) (x := x) (m := m) (t := x.t)
      rowMatch connected establishedHistory establishedAfter suffixReacts suffixNoRtt observed timestamp
      (sampleMatches tv timestamp) (notBefore.rtt_min_floor at_ c slot).2 contained
    have newUna := newSends.2.1
    have newNxt := newSends.2.2.1
    rw [show inc' = procInc inc (Entry.received x m :: es) from rfl, split] at newUna newNxt
    rw [finalUna] at newUna
    rw [finalMax] at newNxt
    have oldIss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [oldSends.1]; rfl
    have span : c.send.max.val - c.send.una.val < 4294967296 :=
      Nat.lt_of_le_of_lt env.flight_le (by decide)
    refine ⟨estimate.1, ?_, ?_, estimate.2⟩
    · refine TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto
        establishedHistory establishedAfter suffixReacts suffixNoRtt
        (rowMatch.last_send_rto connected establishedHistory) ?_
      exact TcpLayerTopDataGeneralGoAdvRow.outstanding_shrinks
        oldIss oldSends.2.1 oldSends.2.2 newUna newNxt advancing.le sent span
    · refine TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer (now := c.now)
        establishedHistory establishedAfter suffixReacts suffixNoRtt oldEntryTime (estimate.1 four).1 ?_ ?_
      · intro _ unacknowledged t0 r0 last
        rw [finalUna] at last
        rw [finalUna, finalMax] at unacknowledged
        exact rowMatch.last_send_rto connected establishedHistory _ t0 r0
          (TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ _ _ _ oldIss oldSends.2.1
            oldSends.2.2 advancing.le unacknowledged span) last
      · rcases finalTimers.2.2.2.1 with off | deadline | ⟨allAcked, _, _, _⟩
        · exact Or.inl off
        · exact Or.inr (Or.inl deadline)
        · exact Or.inr (Or.inr (finalUna.trans (allAcked.trans finalMax.symm)))
  have matchRow (other : PendingFinObservers (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc')
      (sampleMatches : sampleMatchesNative) (noMoreSamples : ∀ e ∈ rs, e.isRtt = false)
      (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
      (explained : karnClearEvidence) :
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ final) final inc' := by
    obtain ⟨rto, lastSendRto, retransmitFloor, _⟩ := rttSync sampleMatches noMoreSamples contained
    have synCompleted : final.send.una ≠ final.send.iss := fun equal =>
      stateFacts.syn_acked.ne (congrArg UScalar.val equal.symm)
    have recordId : slotRecordId at_ final = slotRecordId at_ c := by
      unfold slotRecordId; rw [rowSettings.generation]
    have rowMatchFinal : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ final) c inc :=
      recordId ▸ rowMatch
    have userSettings := rowSettings.user_settings
    simp only [receiveSettings, Prod.mk.injEq] at userSettings
    obtain ⟨keptNagle, -, -, keptTimeout, keptKeepAlive, -, keptTos, keptHop, keptOpened⟩ := userSettings
    have hlog : ∀ o ∈ advReactKept, o.Kept (slotRecordId at_ final) l inc l'
        ((Entry.received x m :: es).map Ev.entry) := by
      intro o ho
      simp only [advReactKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl
      · intro n hn
        rw [show l' = l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest from rfl,
          toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
        exact Or.inl hn
      · intro t
        change bytesSent inc'.proto t = bytesSent inc.proto t
        rw [protoAfter]; exact bytesAfter t
    refine advReact_frame (sfx := (Entry.received x m :: es).map Ev.entry) rowMatchFinal
      (TcpLayerTopFrame.rowBounds_of_rowsInv rows slot) (finalState.trans establishedRow.symm)
      rowSettings.ends rowSettings.agreed rowSettings.repair rowSettings.settings keptNagle
      keptTimeout keptKeepAlive keptTos keptHop keptOpened finalNow sendIss sendFin finalMax hlog
      (fun f hf => ?_)
    cases f
    case not_ended => exact notEnded
    case not_awaiting_rst => exact notAwaitingRst
    case not_pending_abort => exact notPendingAbort
    case no_abort_call => exact noAbort
    case no_owed_rst => exact noOwedRst
    case no_pending_obl => exact clear
    case phase_eq => exact phaseSync
    case listening_eq => exact listening
    case agreed_scaling_sync => exact scalingSync
    case agreed_sack_sync => exact sackSync
    case live_sync => exact live
    case state_sync => exact stateSync
    case fin_called_iff => exact finCalled
    case fin_sent_iff => exact finSent
    case snd_sync => exact sndSync
    case unsent_syn_no_syns => exact fun _ same => (enough.ne same.symm).elim
    case rcv_sync => exact fun _ _ => sync
    case rx_ack_window_sync => exact ackWindowSync
    case rx_urgent_sync => exact fun _ _ _ => urgent
    case agreed_sync => exact agreedSync
    case our_syns_ws => exact synWindows
    case ts_sync => exact other.timestamps
    case settings_sync => exact settingsSync
    case cong_sync => exact other.congestion
    case cubic_sync => exact other.cubic
    case ecn_sync => exact other.ecn
    case owed_sync => exact other.owed
    case path_room => exact pathRoom
    case ecn_setup_syn_ack => exact fun _ _ same => (synCompleted same).elim
    case urgent_sync => exact urgentSync
    case alive_sync => exact other.alive
    case ack_allowance_sync => exact allowance
    case ack_timer_unacked => exact unacked
    case syn_probe_unanswered => exact fun _ same => (synCompleted same).elim
    case tw_retransmit_clear => exact timeWaitClear
    case settings_reads => exact settingsReads
    case crossing_offers =>
      intro _ e
      have hest : established inc.agreed (inc.proto ++ [.received x] ++ proj es) =
          established inc.agreed (inc.proto ++ [.received x]) := by
        unfold established
        rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ quietProtocol,
          TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ quietProtocol]
      change established inc'.agreed inc'.proto = false at e
      rw [agreedAfter, protoAfter, hest, establishedAfter] at e
      cases e
    case retrans_sync => exact retransSync
    case rto_sync => exact rto
    case retrans_timer_ge_lastSend => exact retransmitFloor
    case last_send_rto => exact lastSendRto
    case karn_sync => exact karnSync sampleMatches explained
    case sent_before => exact sentBefore
    case written_eq => exact written
    case send_buf_bytes => exact sendBuffer
    case recv_buf_bytes => exact fun _ _ => buffer
    case recv_early_bytes => exact fun _ _ => early
    case early_above_next => exact earlyAbove
    case kept_fin_backed => exact keptBacked
    case rx_urgent_floor => exact fun _ _ _ => urgentFloor
    all_goals first
      | exact (hf (by decide)).elim
      | simp [Fld.holds, finalState]
  refine ⟨quiet, finalState, pending, marker, keptFinal, backing, geometry, sender, rowSettings,
    ⟨sacks, sackLen, afterAck, selectedAck, ackView, sendCold, tailAgreed,
      tailHasAckWindow, tailLastAckWindow⟩,
    stateFacts, idleFacts, observed, rtoRange, finalTimers, rtoFloor, persistFloor, persistWake,
    timeWait.trans oldTimeWait, farFlag.trans oldFarFlag, by rw [configEq]; exact minRtt,
    reopenClear, finalProbe,
    settingsReads, settingsSync, timeWaitClear, ackOwed, owes, mask, sendReady, unackedArmed,
    allowance, unacked, sndSync, receiveUna, written, sendBuffer, sentBefore, retransSync, urgentSync, ackWindowSync,
    generation, named, pair, phaseSync, notEnded, notAwaitingRst, notPendingAbort, noAbort, noOwedRst,
    listening, finCalled, finSent, sentNow, receiveMss, synWindows, scalingSync, agreedSync, pathRoom,
    earlyAbove, live, stateSync, keptBacked,
    receive, needs, sync, buffer, early, urgent, (fun _ _ _ => urgentFloor),
    clear, rttSync, karnSync, matchRow, fun progress nowLe matched est =>
      let row := processedRow progress nowLe matched
      ⟨row, out row est⟩, out⟩

#print axioms goStep_adv_pending_fin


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
    (effectiveClock : c.now.val = max now.val s.clock.val)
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
    exact arrive_process_step_rel_of_out (s' := s') relation hostReads rows notBefore due slot
      (by rw [established]; trivial) record rowMatch read processed effectiveClock
      rfl rfl rfl rfl rfl rfl advice rfl rfl count other selected

#print axioms take_general_go_pending_fin

end SliceStep

end TcpLayerTopDataGeneralGoAdvReact
