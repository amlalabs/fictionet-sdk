import TcpLayer.Lemmas.Data.Rfc.HandshakeKept
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.ProcRxReactBurstOk
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvReact

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralGo TcpLayerTopDataGeneralGoReact
open TcpLayerTopDataGeneralGoReads (reactTag)

/-- The RFC justifications of the reactions a processed arrival `x` owes after
the log `tr`, exactly as `proc_rx_react_burst_ok` takes them: the
congestion-avoidance and post-repair growth budgets of each send the ACK newly
acknowledges, the RTT witness, the congestion step, the window cut, and the
obligations the ACK opens (a repair's congestion step, and for a once-sent
segment an RTT sample since its send or in this reaction). -/
def AdvReactionOk {Message : Type} (lcfg : LocalConfig) (net : Network) (a : Agreed)
    (tr : List (Entry Message))
    (x : Rx) (m : RecvMore)
    (optRtt optUrg : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (cookie : Bool) : Prop :=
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
    (cookie = false ∨ s.seg.header.flags.syn = false) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    RttSamplingPossible a (tr ++ [.received x m]) i tr.length →
    (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨ ∃ r, optRtt = some r)

section SliceTrace

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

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
    (hreact : AdvReactionOk (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed (inc.own.any Ev.isRebuilt)) :
    EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  have hV := validTraceUntimed_snoc_process_open_compatible htr.2.2.2.2.1
    hm.not_ended hm.not_awaiting_rst hm.not_pending_abort hla hntw hports rfl
    (fun last hl => entry_time_le_proj htime last (List.mem_of_getLast? hl)) hsyn hcompat hrecv
  obtain ⟨hca_rx, hloss5, hrtt_ok, hcong_ok, hcwnd_ok, hrep_new, hrtt_new⟩ := hreact
  have hburst := TcpLayerTopDataProcBurst.proc_rx_react_burst_ok (optRtt := optRtt)
    (optUrg := optUrg) (optCong := optCong) (emitCwndRed := emitCwndRed)
    htr (by exact_flag hm.no_pending_obl) hact (fun _ => hsyn) (fun waiting => by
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
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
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
    (hreact : AdvReactionOk (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed (inc.own.any Ev.isRebuilt)) :
    EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) :=
  go_slice_trace_proc rb key net lwB lwE (x := x) (m := m)
    (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong) (emitCwndRed := emitCwndRed)
    env.time_wait (by rw [env.phase]; intro h; cases h) hm hcompat hla htr hrecv hact hsyn hchallenge
    hurg_ok hurg_new hports htime hlocal hret hreact

#print axioms go_slice_trace_open_compatible

/-- The open-row trace proof when any crossing options have already settled. -/
abbrev go_slice_trace_open (deviceMtu : Aeneas.Std.U32) (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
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
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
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
    (hreact : AdvReactionOk (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed (inc.own.any Ev.isRebuilt)) :
    EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
        inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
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
  exact go_slice_trace_open deviceMtu rb key net lwB lwE env hm hsettled
    (fun h => by rw [hnla] at h; cases h) htr hrecv hact hsyn hchallenge hurg_ok hurg_new hports
    htime hlocal hret hreact

#print axioms go_slice_trace_adv

end SliceTrace

section SliceReads

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoLog (procInc)

/-- The host events after `procEv` of the receive's reactions and the urgent
report, in the log's order. -/
def advRest (nm t : Nat) (optRtt optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) : List (CallsEv Msg) :=
  (optEntry optRtt (Entry.rtt t)).map (reactCall nm) ++
    (match optUrg with
     | none => []
     | some n => [.queueReport nm t (.urgent n)]) ++
    (tailEs t optCong emitCwndRed rs).map (reactCall nm)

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
theorem go_slice_reads_proc (rb : Nat → Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (hcs : cs nm = init ++ [inc])
    (hntw : timeWait inc.agreed inc.proto = false)
    (hnstart : phase inc.agreed inc.proto ≠ .start)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hcompat : CrossingAckCompatible inc.agreed inc.proto x)
    (hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf (rb nm) deviceMtu key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (rb nm) deviceMtu key) tcpEndpointConfig inc.agreed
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
    (hreact : AdvReactionOk (tcpLocalConfigOf (rb nm) deviceMtu key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed (inc.own.any Ev.isRebuilt))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (hstep : ReactionStep deviceMtu (rb nm) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
      rs) :
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: advRest nm x.t optRtt optUrg optCong emitCwndRed rs))
      (Function.update cs nm (init ++ [procInc inc (Entry.received x m :: es)])) (tcpCookieTags cookieKey) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  dsimp only
  have hmem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc hmem
  have htr' := go_slice_trace_proc (rb nm) key net lwB lwE hntw hnstart hm hcompat hla htr hrecv hact hsyn hchallenge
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
    hes hrest hfits hdispatch complete
    (fun n hn => by rw [hnet] at hn; obtain rfl := Option.some.inj hn; exact hT)
  exact ⟨h, (by exact_flag hN)⟩

#print axioms go_slice_reads_proc

/-- `go_slice_reads_adv` on any open row with crossing ACK compatibility. -/
theorem go_slice_reads_open_compatible (rb : Nat → Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hcompat : CrossingAckCompatible inc.agreed inc.proto x)
    (hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf (rb nm) deviceMtu key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (rb nm) deviceMtu key) tcpEndpointConfig inc.agreed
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
    (hreact : AdvReactionOk (tcpLocalConfigOf (rb nm) deviceMtu key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed (inc.own.any Ev.isRebuilt))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (hstep : ReactionStep deviceMtu (rb nm) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
      rs) :
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: advRest nm x.t optRtt optUrg optCong emitCwndRed rs))
      (Function.update cs nm (init ++ [procInc inc (Entry.received x m :: es)])) (tcpCookieTags cookieKey) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) :=
  go_slice_reads_proc rb key net lwB lwE (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg)
    (optCong := optCong) (emitCwndRed := emitCwndRed) (rs := rs)
    hR complete hcs env.time_wait (by rw [env.phase]; intro hh; cases hh) hm hcompat hla hnet hrecv hact
    hsyn hchallenge hurg_ok hurg_new hports htimeH hlocal hret hfits hdispatch hreact hrs hstep

#print axioms go_slice_reads_open_compatible

/-- Host readback when any crossing options have already settled. -/
abbrev go_slice_reads_open (rb : Nat → Usize) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true) :=
  go_slice_reads_open_compatible rb key net lwB lwE (x := x) (m := m) (rs := rs)
    (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong) (emitCwndRed := emitCwndRed)
    hR complete hcs env hm (crossingAckCompatible_of_settled hsettled)

#print axioms go_slice_reads_open

/-- `go_slice_reads_react` for an ACK that may advance SND.UNA: the host reads
the receive, its own reactions, the urgent report and the reactions `rs`, the
record's last log becoming
`procInc inc (.received x m :: (burstEs .. ++ rs))`, given the RFC
justifications of the receive's reactions (`hreact`) and that `rs` is
justified after them (`hstep`). -/
theorem go_slice_reads_adv (rb : Nat → Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hest : c.state = .Established ∨ c.state = .FinWait1) (hiu : c.send.iss.val < c.send.una.val)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf (rb nm) deviceMtu key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (rb nm) deviceMtu key) tcpEndpointConfig inc.agreed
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
    (hreact : AdvReactionOk (tcpLocalConfigOf (rb nm) deviceMtu key) net inc.agreed (entries inc.log) x m optRtt optUrg optCong
      emitCwndRed (inc.own.any Ev.isRebuilt))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (hstep : ReactionStep deviceMtu (rb nm) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs x.t optRtt optUrg optCong emitCwndRed)
      rs) :
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: advRest nm x.t optRtt optUrg optCong emitCwndRed rs))
      (Function.update cs nm (init ++ [procInc inc (Entry.received x m :: es)])) (tcpCookieTags cookieKey) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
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
  exact go_slice_reads_open rb key cookieKey deviceMtu net lwB lwE hR complete hcs env hm
    ((hm.agreed_sync hft hnss).2.2.2.2.2 hestL) (fun h => by rw [hnla] at h; cases h) hnet hrecv
    hact hsyn hchallenge hurg_ok hurg_new hports htimeH hlocal hret hfits hdispatch hreact hrs hstep

#print axioms go_slice_reads_adv

end SliceReads

section SliceOut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

variable {M Bf Rn Rw Ow : Type}

/-- The host-step clauses of `ProcOut` for a processed arrival `x` at the row's
clock with the receive's own reactions and the reactions `rs` (the record's
new last log `procInc inc (.received x m :: (burstEs .. ++ rs))`, the host's
events `procEv :: advRest ..`), whatever the row's state: the host reads the
extended log (`hreads`), and the processed row `c'` keeps the generation, the
ends, the clock, the deferred bit and the negative advice, is neither CLOSED
nor LISTEN, and changes its reports only by the urgent report. Then `c'`
meets `ProcOut` given its `ProcRowOk`. -/
theorem procOut_of_adv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hxt : x.t = c.now.val) (taken : x.d.action = .process) (kept : HandshakeKept inc.agreed inc.proto x)
    (hfresh : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs))
      (Function.update cs (slotRecordId at_ c)
        (init ++ [procInc inc (Entry.received x m :: (burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs))])) (tcpCookieTags cookieKey))
    (gen : c'.generation = c.generation) (ends : c'.ends = c.ends)
    (not_closed : c'.state ≠ .Closed) (not_listen : c'.state ≠ .Listen)
    (clk : c'.now = c.now) (step : TcpEffect.TimerStep c' c)
    (defbit : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (adv : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed)
    (hnone : optUrg = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c)
    (hsome : ∀ n, optUrg = some n → UrgentSet c.reports c'.reports n)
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
    ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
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
      taken := taken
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
      now_eq := by rw [clk]; exact hnow
      timer := step.at_now
      deferred := defbit
      reports_none := hnone
      reports_some := hsome
      advice := adv
      ok := hok
      agreed := fun _ => rfl
      takesFirst := fun none_ => .of_none (by
        rw [proto, show inc.proto ++ Event.received x :: proj rr = (inc.proto ++ [.received x]) ++ proj rr by simp,
          peerSyn_sends (List.any_eq_false.mpr fun e member => by
            obtain ⟨⟨_, rfl⟩, -⟩ := proj_reactions hrsx e member; nofun)]
        exact kept.peerSyn.trans none_)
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
    rw [← List.singleton_append, ← List.append_assoc]
    exact TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet _ _
      (fun e he => by
        obtain ⟨⟨t', rfl⟩, -⟩ := proj_reactions hrsx e he
        exact ⟨rfl, fun r hr => by cases hr⟩) (by
        unfold TcpLayerTopDataGeneralGoSyns.SynsAgree
        rw [kept.crossing, TcpLayerTopDataRfcRx.ourSyns_snoc_received]
        exact hRows.all_syns_ws _ hmatch0.in_names inc hmem)
  · intro hrec
    have h := hacks hrec
    rw [hp2] at h
    exact h

#print axioms procOut_of_adv

end SliceOut
end TcpLayerTopDataGeneralGoAdvReact
