import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.AgreedSame
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.Event.Common
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Traces
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.Host.ReadsSwap.Same
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # SYN-RECEIVED: the host's reading after a crossing `<SYN,ACK>`

RFC 9293 section 3.10.7.4 with RFC 7323 sections 2.2 and 3.2: in a
simultaneous open, the crossing `<SYN,ACK>` reaches the row after the peer's
bare `<SYN>` was processed. It is answered with an ACK (not processed), and
its options can complete the negotiation the crossed SYNs left open, so the
record's last log is read from then on under another `Agreed` `a'`.

`synRecvCrossing_hostReads`: the host reads the record's log with the arrival
appended, under `a'`, from

* `Same inc.agreed a' inc.proto` (the two read the log before the arrival the
  same) and `AgreedOk` of `a'` at every prefix of it and after the arrival;
* the arrival's own rules under `a'` (`RecvOk`, `ChallengeArrivalOk`);
* the row match's facts of the log before it (not ended, no pending abort or
  obligation, not TIME-WAIT, past the start), the times, ports and route.

The endpoint rules of the old log carry over by
`TcpLayerTopAgreedSame.endpointTraceUntimed_agreed_same`, the new entry is
appended by `TcpLayerTopDataArriveRfcCore.endpointTraceUntimed_snoc_nonProcess_open`,
and the record list by
`TcpLayerTopHandshakeHostReadsSwapSame.hostReads_snoc_conn_received_swap_same`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopAgreedSameBase (Same)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvCrossingLog

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The host reads the crossing `<SYN,ACK>` into the record's last log, read
from then on under `a'`. -/
theorem synRecvCrossing_hostReads {rb : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network} {x : Rx} {m : RecvMore}
    (a' : Agreed)
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hnm : nm ∈ names (toHostLog l)) (hcs : cs nm = init ++ [inc])
    (hnet : network inc.pair = some net)
    (hreo : inc.start ≠ .reopened) (hres : inc.start.isResumed = false)
    (hsame : Same inc.agreed a' inc.proto)
    (hts_eq : a'.tsOk = inc.agreed.tsOk)
    (hag : ∀ pe ∈ withPrefix inc.proto,
      AgreedOk net.version (tcpLocalConfigOf (rb nm) deviceMtu key).rcvShiftWanted (pe.1 ++ [pe.2]) a')
    (hagNew : AgreedOk net.version (tcpLocalConfigOf (rb nm) deviceMtu key).rcvShiftWanted
      (inc.proto ++ [.received x]) a')
    (hend : ended inc.proto = false) (hawait : awaitingRstClose inc.proto = false)
    (hpab : pendingAbort inc.agreed inc.proto = false)
    (hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (htw : timeWait inc.agreed inc.proto = false)
    (hph : phase inc.agreed inc.proto ≠ .start)
    (hnab : (entries inc.log).any Entry.abortCall = false)
    (hno : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648)
    (hrecv : RecvOk net (tcpLocalConfigOf (rb nm) deviceMtu key) a' inc.proto x)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (rb nm) deviceMtu key) tcpEndpointConfig a'
      (entries inc.log) x)
    (htime_host : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (htime_tr : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (htime_p : ∀ last, inc.proto.getLast? = some last → last.time ≤ x.t)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (hlocal : m.localAddress = net.localAddress)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hne : x.d.action ≠ .process)
    (hnr : x.d.action ≠ .toListen ∧ x.d.action ≠ .reopen)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair)) :
    HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [TcpLayerTopDataGeneralProcEvs.procEv nm inc.pair x m]))
      (Function.update cs nm
        (init ++ [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m])) (tcpCookieTags cookieKey) := by
  have hinc_mem : inc ∈ cs nm := by rw [hcs]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hinc_mem
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj hnet0
  have hsame' : Same inc.agreed a' (proj (entries inc.log)) := hsame
  -- The old log under `a'`.
  let swapped := TcpLayerTopHandshakeHostReadsSwap.swapCs cs nm init inc a'
  let old : Inc Msg := { inc with agreed := a' }
  have hsw0 : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) swapped (tcpCookieTags cookieKey) :=
    TcpLayerTopHandshakeHostReadsSwapSame.hostReads_agreed_swap_same a' hR hcs hnm hend hreo hres hsame
      (fun net' netRead => by rw [hnet] at netRead; obtain rfl := Option.some.inj netRead; exact hag)
      (fun net' netRead => by
        rw [hnet] at netRead
        obtain rfl := Option.some.inj netRead
        rw [hts_eq]
        exact htr0.2.2.2.2.1.2.2.2.2.2.2.2.1)
  have hswcs : swapped nm = init ++ [old] := by
    simp [swapped, old, TcpLayerTopHandshakeHostReadsSwap.swapCs]
  have htr' : EndpointTraceUntimed (tcpLocalConfigOf (rb nm) deviceMtu) key net 0 tcpEndpointConfig a'
      (entries inc.log) inc.start.isReopened
      (hostStaleOffer (toHostLog l) swapped nm old) (hostHandedOff (toHostLog l) swapped nm old)
      (old.own.any Ev.isRebuilt) := by
    obtain ⟨net', read, _, trace⟩ := (hsw0.1 nm hnm).incOk old (by rw [hswcs]; simp)
    have same : net' = net := Option.some.inj (read.symm.trans hnet)
    subst net'
    exact trace
  have hno' := TcpLayerTopAgreedSame.noPendingEndpointObligations_agreed_same tcpEndpointConfig
    inc.agreed a' inc.start.isReopened hsame' hno
  -- The arrival's rules under `a'`.
  have hpab' : pendingAbort a' inc.proto = false := by
    rw [← TcpLayerTopAgreedSameEventCommon.pendingAbort_agreed inc.agreed a' hsame]; exact hpab
  have hla' : lastAck a' inc.proto = true → ourFinAcked a' inc.proto = false := by
    rw [← TcpLayerTopAgreedSameEventCommon.lastAck_agreed inc.agreed a' hsame,
      ← TcpLayerTopAgreedSameEventCommon.ourFinAcked_agreed inc.agreed a' hsame]
    exact hla
  have htw' : timeWait a' inc.proto = false := by
    rw [← TcpLayerTopAgreedSameEventCommon.timeWait_agreed inc.agreed a' hsame]; exact htw
  have hev : EventOk net (tcpLocalConfigOf (rb nm) deviceMtu key) a' (inc.proto, .received x) := by
    refine ⟨hagNew, hend, fun h0 => ?_, fun h0 => ?_, fun h1 h2 => ?_, fun h0 _ => ?_, hrecv⟩
    · have h0' : awaitingRstClose inc.proto = true := h0
      rw [hawait] at h0'; cases h0'
    · have h0' : pendingAbort a' inc.proto = true := h0
      rw [hpab'] at h0'; cases h0'
    · have h1' : lastAck a' inc.proto = true := h1
      have h2' : ourFinAcked a' inc.proto = true := h2
      rw [hla' h1'] at h2'; cases h2'
    · have h0' : timeWait a' inc.proto = true := h0
      rw [htw'] at h0'; cases h0'
  have hvalid' : ValidTraceUntimed (tcpLocalConfigOf (rb nm) deviceMtu) key net 0 a' (inc.proto ++ [.received x]) :=
    TcpLayerTopDataRfcRx.validTraceUntimed_snoc_received htr'.2.2.2.2.1 hports
      (fun cap hcap => by simp [tcpLocalConfigOf] at hcap) htime_p hev
  have htr'' := TcpLayerTopDataArriveRfcCore.endpointTraceUntimed_snoc_nonProcess_open (m := m)
    htr' hno' hend
    (by rw [← TcpLayerTopAgreedSameEventCommon.timeWait_agreed inc.agreed a' hsame']; exact htw)
    hchallenge
    (by rw [← TcpLayerTopAgreedSameEventCommon.phase_agreed inc.agreed a' hsame']; exact hph)
    htime_tr hvalid' hlocal hretRoute hnab hne
    (by rw [← TcpLayerTopAgreedSameBase.sndState_agreed_same inc.agreed a' _ hsame']; exact hflt)
  have before : (TcpLayerTopRecoverable.extendLast old (.entry (.received x m))).Ok
      (tcpLocalConfigOf (rb nm) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) swapped nm old) (hostHandedOff (toHostLog l) swapped nm old) := by
    refine ⟨net, hnet, fun e0 he0 => ?_, ?_⟩
    · simp only [TcpLayerTopRecoverable.extendLast, old, List.mem_append, List.mem_singleton] at he0
      rcases he0 with he0 | rfl
      · exact hown0 e0 he0
      · trivial
    · show EndpointTraceUntimed (tcpLocalConfigOf (rb nm) deviceMtu) key net 0 tcpEndpointConfig a'
        (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) inc.start.isReopened
        (hostStaleOffer (toHostLog l) swapped nm old) (hostHandedOff (toHostLog l) swapped nm old)
        ((TcpLayerTopRecoverable.extendLast old (.entry (.received x m))).own.any Ev.isRebuilt)
      rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
      exact_flag htr''
  have contextual := TcpLayerTopDataRfcHostRx.incOk_snoc_received_non_stale
    (x := x) (m := m) hsw0 hnm hswcs complete (by
      change isTwSynDrop a' inc.proto x = false
      simp [isTwSynDrop, htw']) before
  have readings : TcpLayerTopRecoverable.csSnoc swapped nm init old (.entry (.received x m)) =
      (fun n => if n = nm then init ++ [{ inc with agreed := a', own := inc.own ++ [.entry (.received x m)] }]
        else cs n) := by
    funext n
    by_cases hn : n = nm <;>
      simp [TcpLayerTopRecoverable.csSnoc, TcpLayerTopRecoverable.extendLast, swapped, old,
        TcpLayerTopHandshakeHostReadsSwap.swapCs, hn]
  dsimp only at contextual
  rw [readings] at contextual
  have hsw := TcpLayerTopHandshakeHostReadsSwapSame.hostReads_snoc_conn_received_swap_same a' hR hnm
    hcs hreo hres hsame
    (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hag)
    hend hph htime_host contextual complete hfits hnr hdispatch
  rw [toHostLog_append]
  have hfun : (Function.update cs nm
        (init ++ [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m])) =
      (fun n => if n = nm then
        init ++ [{ inc with agreed := a', own := inc.own ++ [.entry (.received x m)] }] else cs n) := by
    funext n
    by_cases hn : n = nm
    · subst hn; simp only [Function.update_self, ↓reduceIte]; rfl
    · simp only [Function.update_of_ne hn, hn, ↓reduceIte]
  rw [hfun]
  exact hsw

#print axioms synRecvCrossing_hostReads

end TcpLayerTopHandshakeSynRecvCrossingLog
