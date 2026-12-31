import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Traces
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceivedOfTcb
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Endpoint
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace.ConnRstAfter
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Ports
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Timers.Send.Endpoint.EndpointTraceUntimedAndNoPendingSnocSent
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # Phase 1 (`Handshake`): the record's logs after a bad ACK and its reset

RFC 9293 §3.10.7.3 (SYN-SENT, first check) and §3.10.7.4 (SYN-RECEIVED,
fifth check): an arriving segment whose ACK is not acceptable is answered
with `<SEQ=SEG.ACK><CTL=RST>`. `CallsEv.connRstOwe t nm pair x m tx more`
logs the arrival `x` (`RxAction.replyRst`) and the reset `tx` on the record
`nm`: two host events `.conn nm` (`.received x m`, then `.sent tx more`).

`connRst_hostReads`: for a live connection log `inc` before the peer's
segments are processed into an established state (any phase but `start`,
not ended), the host still reads its events (`HostReads`) once both events
are on the record's last log, the extended log is correct for its pair
(`Inc.Ok`), and it owes no endpoint obligation. The reset is
`TcpLayerTopHandshakeSynRecvRstRfc.replyRstTx`; the protocol log facts are
`TcpLayerTopHandshakeSynRecvRstTrace`'s and `RstRfc`'s, the endpoint ones
`RstEndpoint.sentEndpointObl_replyRst` and `RstRx`'s.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowPath (pathLimit_ge_of)
open TcpLayerTopRecoverable (extendLast csSnoc sentTag hostReads_snoc current_last total
  hostReads_entries_ports_localAddr entries_time_le_of_hostReads)
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx rstLen rstLen_le rstTx_fields rstTx_flags)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeConnRstLog

/-- The ports every event of a connection log names, and the arrival's. -/
private theorem ports_of_log {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg} {net : Network}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) (hnm : nm ∈ names L) (hinc : inc ∈ cs nm)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr : EndpointTraceUntimed (ownConfig cfgOf nm) secret net tolPpm cfg inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff (inc.own.any Ev.isRebuilt))
    {x : Rx}
    (hdp : x.seg.header.dstPort = inc.pair.localSocket.port)
    (hsp : x.seg.header.srcPort = inc.pair.remoteSocket.port) :
    ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
  have hp_mem := hostReads_entries_ports_localAddr hR hnm inc hinc
  intro q hq
  obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
  rcases List.mem_append.mp he with he | he
  · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
    cases en with
    | sent s n =>
      simp [Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hp_mem.1 s n hen; rw [← hfe, h1.1, h1.2.1]
    | received r m0 =>
      simp [Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hp_mem.2 r m0 hen; rw [← hfe, h1.1, h1.2.1]
    | wire w =>
      simp [Entry.event?] at hev; subst hev
      have hsh := htr.1 (.wire w) hen
      cases w <;> simp at hsh hfe
    | user _ uc =>
      cases uc <;> simp [Entry.event?] at hev
      subst hev; simp at hfe
    | _ => simp [Entry.event?] at hev
  · simp only [List.mem_singleton] at he; subst he
    simp only [Option.some.injEq] at hfe
    rw [← hfe, hdp, hsp]

/-- A received segment sends no data. -/
theorem bytesSent_snoc_received (p : List Event) (x : Rx) :
    bytesSent (p ++ [.received x]) = bytesSent p := by
  unfold bytesSent
  rw [TcpLayerTopDataRfcRx.txs_snoc_received]

/-- An arrival that is not processed (and no crossing SYN,ACK) leaves whether Timestamps are
in use. -/
theorem tsOkNow_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) (hnc : crossingSynAck p x = false) :
    tsOkNow a (p ++ [.received x]) = tsOkNow a p := by
  unfold tsOkNow handshakeSeen
  rw [TcpLayerTopDataArriveRfcCore.peerSyn_snoc_nonProcess p x hne,
    TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess p x hne hnc,
    TcpLayerTopDataRfcRx.ourSyns_snoc_received]

/-- The TSvals of the last segment received, after `.received x`. -/
theorem lastRxTsVals_snoc_received (p : List Event) (x : Rx) :
    lastRxTsVals (p ++ [.received x]) = x.seg.tsValues.map (·.1) := by
  simp [lastRxTsVals, rxs, List.filterMap_append, Event.rx?]

/-- The arrival `x` (`RxAction.replyRst`) and the reset `rstTx net x.seg t stamp hold`
(either form of `RstFormOk x.seg`) that answers it, on the last log `inc` of record `nm`: the host's reading,
the extended log's correctness, and no pending endpoint obligation. -/
theorem connRst_hostReads_rstTx_of_tcb {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {t : Nat} {stamp : Option UInt32} {hold : UInt32 → Bool}
    {more : SendMore} {tsval : UInt32}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies)
    (hnm : nm ∈ names L) (hcs : cs nm = init ++ [inc])
    (hnet : network inc.pair = some net)
    (htime : ∀ ev ∈ L, ∀ te, ev.time = some te → te ≤ t)
    (hxt : x.t = t)
    -- The log before the arrival:
    (hend : ended inc.proto = false)
    (hnar : awaitingRstClose inc.proto = false)
    (hnpa : pendingAbort inc.agreed inc.proto = false)
    (hnla : lastAck inc.agreed inc.proto = false)
    (hntw : timeWait inc.agreed inc.proto = false)
    (hnab : (entries inc.log).any Entry.abortCall = false)
    (hnp : NoPendingEndpointObligations cfg inc.agreed (entries inc.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hopen : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true)
    (hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648)
    (hpath : ∀ e ∈ inc.proto, ∀ t0 n,
      (e = .pathMtuReduced t0 n ∨ e = .pathMtuConfirmed t0 n) → fixedHeaderLen + 12 ≤ n)
    (hpl0 : fixedHeaderLen + 12 ≤ (((cfgOf secret).of nm).pathVersion net.version).initialPathLimit)
    (hcap : ((cfgOf secret).of nm).maxSndWndCap = none)
    -- The arrival:
    (hchallenge : ChallengeArrivalOk ((cfgOf secret).of nm) cfg inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net ((cfgOf secret).of nm) inc.agreed inc.proto x)
    (hact : x.d.action = .replyRst)
    (htsStart : phase inc.agreed inc.proto = .start → x.seg.isInitialSyn = true →
      x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (hstamp : x.seg.header.flags.ack = false → ∀ e, stamp = some e → e ∈ x.seg.tsValues.map (·.1))
    (htsval : stamp.isSome = true →
      tsval = ((cfgOf secret).of nm).tsValue net x.seg.header.dstPort x.seg.header.srcPort t ∨
        (tsval = 0 ∧ tsOkNow inc.agreed inc.proto = false))
    (htsClock : stamp.isSome = true → tsval ≠ 0 →
      TsClockOk ((cfgOf secret).of nm).clock tolPpm (bytesSent inc.proto) mslMs)
    (hnc : crossingSynAck inc.proto x = false)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs L) inc.pair x.arrival (.tcb inc.pair))
    -- The reset:
    (hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y)
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow cfg (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L) :
    let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
    let tx := rstTx net x.seg t stamp hold (tsval := tsval)
    let inc2 : Inc Msg := extendLast inc1 (.entry (.sent tx more))
    let log' := L ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩,
      .conn nm ⟨some inc.pair, none, .entry (.sent tx more)⟩]
    let records' := fun n => if n = nm then init ++ [inc2] else cs n
    HostReads cfgOf secret tolPpm cfg log' records' cookies ∧
    inc2.Ok (ownConfig cfgOf nm) secret tolPpm cfg (hostStaleOffer log' records' nm inc2)
      (hostHandedOff log' records' nm inc2) ∧
    NoPendingEndpointObligations cfg inc.agreed (entries inc2.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
    inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
  intro inc1 tx inc2
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have hinc_mem : inc ∈ cs nm := by rw [hcs]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hinc_mem
  rw [hnet] at hnet0; obtain rfl := Option.some.inj hnet0
  have hvalid0 : ValidTraceUntimed (ownConfig cfgOf nm) secret net tolPpm inc.agreed inc.proto := htr0.2.2.2.2.1
  have hht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t := htime
  -- Times.
  have htime_tr : ∀ y ∈ entries inc.log, y.time ≤ x.t := by
    intro y hy; rw [hxt]; exact entries_time_le_of_hostReads hR hht hnm inc hinc_mem y hy
  have htime_proto : ∀ ev ∈ inc.proto, ev.time ≤ x.t := by
    intro ev hev; rw [hxt]
    exact Uniq.proto_event_time_le hR hht hnm hinc_mem hev
  -- Ports.
  have hports_all := ports_of_log hR hnm hinc_mem htr0 hfits.1 hfits.2.1
  have hports' : ConnectionPortsOk (inc.proto ++ [.received x]) := by
    unfold ConnectionPortsOk; dsimp only
    intro a ha b hb; rw [hports_all a ha, hports_all b hb]
  -- The arrival: protocol log.
  have hv1 : ValidTraceUntimed (ownConfig cfgOf nm) secret net tolPpm inc.agreed (inc.proto ++ [.received x]) :=
    TcpLayerTopDataArriveRfcCore.validTraceUntimed_snoc_nonProcess_open hvalid0 hend hnar hnpa
      (fun h0 => by rw [hnla] at h0; cases h0) hntw hports' hcap
      (fun l0 hl0 => htime_proto l0 (List.mem_of_getLast? hl0)) hne hnc hrecv
  have hflags := TcpLayerTopHandshakeSynSentDropSpec.state_flags_snoc_np hne inc.agreed inc.proto
  have hend1 : ended (inc.proto ++ [.received x]) = false :=
    by rw [TcpLayerTopHandshakeSynRecvRstRx.ended_snoc_replyRst_rx _ _ hact, hend]
  have hnar1 : awaitingRstClose (inc.proto ++ [.received x]) = false :=
    TcpLayerTopHandshakeSynRecvRstRx.awaitingRstClose_snoc_replyRst_rx _ _ hact
  have howed1 : owedReplies inc.agreed (inc.proto ++ [.received x]) =
      owedReplies inc.agreed inc.proto ++ [.rst x.seg] :=
    TcpLayerTopHandshakeSynRecvRstTrace.owedReplies_snoc_rx_replyRst inc.agreed inc.proto x _ rfl hact
  -- The reset: protocol log.
  have hports_rst : ∀ pe ∈ (inc.proto ++ [Event.received x]).filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (x.seg.header.dstPort, x.seg.header.srcPort) := by
    intro pe hpe; rw [hports_all pe hpe, hfits.1, hfits.2.1]
  have hpl : rstLen stamp (tsval := tsval) ≤
      pathLimit (((cfgOf secret).of nm).pathVersion net.version) (inc.proto ++ [.received x]) :=
    Nat.le_trans (rstLen_le stamp (tsval := tsval)) (pathLimit_ge_of _ _ _ hpl0 (fun e he t0 n hn => by
      rcases List.mem_append.mp he with he | he
      · exact hpath e he t0 n hn
      · simp only [List.mem_singleton] at he; subst he; rcases hn with h0 | h0 <;> cases h0))
  have hv2 : ValidTraceUntimed (ownConfig cfgOf nm) secret net tolPpm inc.agreed
      ((inc.proto ++ [.received x]) ++ [.sent tx]) :=
    TcpLayerTopHandshakeSynRecvRstRfc.validTraceUntimed_snoc_rstTxWithTimestamp (ownConfig cfgOf nm) secret net tolPpm
      inc.agreed (inc.proto ++ [.received x]) x.seg t stamp hold (owedReplies inc.agreed inc.proto) []
      hv1
      (fun ev hev => by
        rcases List.mem_append.mp hev with hev | hev
        · rw [← hxt]; exact htime_proto ev hev
        · simp only [List.mem_singleton] at hev; subst hev; exact Nat.le_of_eq hxt)
      hend1 hnar1 (TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx inc.agreed inc.proto x)
      (fun ⟨h1, _⟩ => by rw [hflags.2.2.1, hnla] at h1; cases h1)
      (fun ⟨h1, _⟩ => by rw [hflags.1, hntw] at h1; cases h1)
      howed1 (fun hno e he => by rw [lastRxTsVals_snoc_received]; exact hstamp hno e he)
      hhold hports_rst tsval hpl
      (fun present => by rw [tsOkNow_snoc_nonProcess _ _ _ hne hnc]; exact htsval present)
      (fun present nonzero => by rw [bytesSent_snoc_received]; exact htsClock present nonzero)
  -- Endpoint logs.
  have hent1 : entries inc1.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hproto1 : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries inc1.log) = _
    rw [hent1, TcpLayerTopDataRfcRx.proj_snoc_received]; rfl
  have hent2 : entries inc2.log = entries inc1.log ++ [.sent tx more] := by
    show entries (inc1.carried ++ (inc1.own ++ [.entry (.sent tx more)])) =
      entries (inc1.carried ++ inc1.own) ++ [.sent tx more]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hproto2 : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
    show proj (entries inc2.log) = _
    rw [hent2, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent, ← hproto1]; rfl
  have hloc_net : m.localAddress = net.localAddress := by
    rw [hfits.2.2]
    unfold network at hnet
    cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
      simp [hla, hra] at hnet
    · subst hnet; rfl
    · subst hnet; rfl
  have hmore_net : more.localAddress = net.localAddress := by rw [hmore_loc, ← hfits.2.2]; exact hloc_net
  have htr1 : EndpointTraceUntimed (ownConfig cfgOf nm) secret net tolPpm cfg inc.agreed
      (entries inc.log ++ [.received x m]) inc.start.isReopened
      (hostStaleOffer L cs nm inc) (hostHandedOff L cs nm inc) (inc.own.any Ev.isRebuilt) :=
    TcpLayerTopDataArriveRfcCore.endpointTraceUntimed_snoc_nonProcess
      htr0 (by exact_flag hnp) hend hntw hchallenge
      htime_tr (by rw [show proj (entries inc.log) = inc.proto from rfl]; exact hv1) hloc_net
      hretRoute hnab hne (fun hp hs _ => htsStart hp hs) hflt
  have hnp1 : NoPendingEndpointObligations cfg inc.agreed (entries inc.log ++ [.received x m])
      inc.start.isReopened (inc.own.any Ev.isRebuilt) :=
    TcpLayerTopHandshakeSynRecvRstRx.noPendingEndpointObligations_snoc_replyRst cfg inc.agreed
      (entries inc.log) inc.start.isReopened x m hact hflt hnp
  have hlocAddr : (∀ i y n, i < (entries inc.log ++ [Entry.received x m]).length →
        (entries inc.log ++ [.received x m])[i]? = some (.sent y n) →
        more.localAddress = n.localAddress) ∧
      (∀ i y n, i < (entries inc.log ++ [Entry.received x m]).length →
        (entries inc.log ++ [.received x m])[i]? = some (.received y n) →
        more.localAddress = n.localAddress) := by
    have hp_mem := hostReads_entries_ports_localAddr hR hnm inc hinc_mem
    refine ⟨fun i y n _ hi => ?_, fun i y n _ hi => ?_⟩
    · have hmem := List.mem_of_getElem? hi
      rcases List.mem_append.mp hmem with h1 | h1
      · rw [hmore_loc, (hp_mem.1 y n h1).2.2]
      · simp at h1
    · have hmem := List.mem_of_getElem? hi
      rcases List.mem_append.mp hmem with h1 | h1
      · rw [hmore_loc, (hp_mem.2 y n h1).2.2]
      · simp only [List.mem_singleton, Entry.received.injEq] at h1
        obtain ⟨-, rfl⟩ := h1; rw [hmore_loc, hfits.2.2]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hR1ok, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hLRok, -⟩ := id htr1
  have hobl := TcpLayerTopHandshakeSynRecvRstEndpoint.sentEndpointObl_rstTx
    (reopened := inc.start.isReopened) net ((cfgOf secret).of nm) cfg inc.agreed
    (entries inc.log ++ [.received x m]) x.seg t stamp hold more (tsval := tsval) hR1ok hLRok hmore_net
    hipf hlocAddr
  have hok1 : inc1.Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer L cs nm inc) (hostHandedOff L cs nm inc) := by
    refine ⟨net, hnet, fun e0 he0 => ?_, by rw [hent1]; exact_flag htr1⟩
    simp only [inc1, List.mem_append, List.mem_singleton] at he0
    rcases he0 with he0 | rfl
    · exact hown0 e0 he0
    · trivial
  let ev1 : HostEv Msg := .conn nm ⟨some inc.pair, none, .entry (.received x m)⟩
  let cs1 : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc1] else cs n
  have contextual := TcpLayerTopDataRfcHostRx.incOk_snoc_received_non_stale
    (x := x) (m := m) hR hnm hcs complete (by simp [isTwSynDrop, hntw]) hok1
  have htr1Context :
      EndpointTraceUntimed (ownConfig cfgOf nm) secret net tolPpm cfg inc.agreed
        (entries inc.log ++ [.received x m]) inc.start.isReopened
        (hostStaleOffer (L ++ [ev1]) cs1 nm inc1) (hostHandedOff (L ++ [ev1]) cs1 nm inc1)
        (inc.own.any Ev.isRebuilt) := by
    obtain ⟨network', found, _, trace⟩ := contextual
    change network inc.pair = some network' at found
    rw [hnet] at found
    obtain rfl := Option.some.inj found
    change EndpointTraceUntimed (ownConfig cfgOf nm) secret net tolPpm cfg inc.agreed (entries inc1.log)
      inc.start.isReopened (hostStaleOffer (L ++ [ev1]) cs1 nm inc1)
      (hostHandedOff (L ++ [ev1]) cs1 nm inc1) (inc1.own.any Ev.isRebuilt) at trace
    rw [hent1] at trace
    exact trace.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry inc.own _)
  have hstep2 := TcpLayerTopTimersSendEndpoint.endpointTraceUntimed_and_noPending_snoc_sent (ownConfig cfgOf nm)
    secret net tolPpm cfg inc.agreed (entries inc.log ++ [.received x m]) inc.start.isReopened tx more
    htr1Context (by exact_flag hnp1)
    (fun y hy => by
      show y.time ≤ t
      rcases List.mem_append.mp hy with h0 | h0
      · rw [← hxt]; exact htime_tr y h0
      · simp only [List.mem_singleton] at h0; subst h0; exact Nat.le_of_eq hxt)
    (fun _ => by
      rw [TcpLayerTopDataRfcRx.proj_snoc_received]
      show owedReplies inc.agreed (inc.proto ++ [.received x]) ≠ []
      rw [howed1]; simp)
    (by rw [TcpLayerTopDataRfcRx.proj_snoc_received]; exact hend1)
    (by rw [List.any_append, hnab]; rfl)
    (by
      rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent, TcpLayerTopDataRfcRx.proj_snoc_received]
      exact hv2)
    (hobl.handed _)
    (by
      intro synAck
      have noSyn := (rstTx_flags net x.seg t stamp hold (tsval := tsval)).2.1
      simp [tx, Segment.isSynAck, noSyn] at synAck)
    (by
      intro initial
      have noSyn := (rstTx_flags net x.seg t stamp hold (tsval := tsval)).2.1
      simp [tx, Segment.isInitialSyn, noSyn] at initial)
  -- The extended logs are correct for their pair.
  have hok2 : inc2.Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer (L ++ [ev1]) cs1 nm inc1) (hostHandedOff (L ++ [ev1]) cs1 nm inc1) := by
    refine ⟨net, hnet, fun e0 he0 => ?_, by rw [hent2, hent1]; exact_flag hstep2.1⟩
    simp only [inc2, inc1, extendLast, List.mem_append, List.mem_singleton] at he0
    rcases he0 with (he0 | rfl) | rfl
    · exact hown0 e0 he0
    · trivial
    · trivial
  -- The host's reading, one event at a time.
  have hre1 : IncReopens (ownConfig cfgOf nm) secret tolPpm (init ++ [inc1]) :=
    TcpLayerTopCloseReopen.incReopens_extendLast_nonToListen hR hnm hcs
      (e := .entry (.received x m)) (t := t)
      hht (by simp [Ev.time, Entry.time, hxt])
      (fun r m0 h0 => by
        simp only [Ev.entry.injEq, Entry.received.injEq] at h0
        obtain ⟨rfl, -⟩ := h0; rw [hact]; decide)
      (fun t0 h0 => by cases h0)
      (by
        show (sndState inc.agreed inc1.proto).iss = (sndState inc.agreed inc.proto).iss
        rw [hproto1, TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne])
      hok1
  have hR1 := TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received_of_tcb hR hnm hcs hend hopen
    (fun ev hev te hte => by rw [hxt]; exact htime ev hev te hte) hfits
    ⟨by rw [hact]; decide, by rw [hact]; decide⟩ hre1 hdispatch complete contextual
  dsimp only at hR1
  -- The reset, appended to the arrival's log.
  have hcs1 : cs1 nm = init ++ [inc1] := by simp [cs1]
  have hnm1 : nm ∈ names (L ++ [ev1]) := by
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hnm
  have hht1 : ∀ e ∈ L ++ [ev1], ∀ ta, e.time = some ta → ta ≤ t := by
    intro e he ta hta
    rcases List.mem_append.mp he with h0 | h0
    · exact htime e h0 ta hta
    · simp only [List.mem_singleton] at h0; subst h0
      simp only [ev1, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
      rw [← hta, hxt]
  have hquiet := TcpLayerTopHandshakeSynRecvRstObs.quietRst_rstTx net x.seg t stamp hold (tsval := tsval)
  have hend2 : ended inc2.proto = false := by
    rw [hproto2]
    exact TcpLayerTopHandshakeSynRecvRstRfc.ended_snoc_rstTx net x.seg t stamp hold (tsval := tsval) _ hend1 hnar1
  have htag : TagOk inc1.pair (sentTag inc.pair tx more) := by
    unfold TagOk Fits
    refine ⟨fun q hq => by simp [sentTag] at hq; exact hq.symm, fun _ => rfl, fun lp rp la h0 => ?_,
      by simp [sentTag, Ev.openCall, OpensOk]⟩
    simp only [sentTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl, rfl⟩ := h0
    exact ⟨by rw [(rstTx_fields net x.seg t stamp hold (tsval := tsval)).1, hfits.1],
      by rw [(rstTx_fields net x.seg t stamp hold (tsval := tsval)).2.1, hfits.2.1], hmore_loc⟩
  have htcb : ∀ p, p ∈ (stateOf (init ++ [extendLast inc1 (sentTag inc.pair tx more).ev])
        (total init + inc1.own.length + 1) (awaitsAt nm (L ++ [ev1]))).tcbs →
      p ∈ (stateOf (init ++ [inc1]) (total init + inc1.own.length) (awaitsAt nm (L ++ [ev1]))).tcbs := by
    intro p hp
    have hk : total init + inc1.own.length + 1 =
        total init + (extendLast inc1 (.entry (.sent tx more))).own.length := by
      simp [extendLast, Nat.add_assoc]
    have hlast1 := current_last inc1 init
    have hlast2 := current_last (extendLast inc1 (.entry (.sent tx more))) init
    rw [← hk] at hlast2
    unfold stateOf at hp ⊢
    rw [show (sentTag inc.pair tx more).ev = .entry (.sent tx more) from rfl, hlast2] at hp
    rw [hlast1]
    dsimp only at hp ⊢
    have hpe2 : proj (entries ((extendLast inc1 (.entry (.sent tx more))).carried ++
        (extendLast inc1 (.entry (.sent tx more))).own)) =
        (inc.proto ++ [.received x]) ++ [.sent tx] := hproto2
    have hpe1 : proj (entries (inc1.carried ++ inc1.own)) = inc.proto ++ [.received x] := hproto1
    rw [hpe2] at hp; rw [hpe1]
    have hend2' : ended ((inc.proto ++ [.received x]) ++ [.sent tx]) = false := by
      rw [← hproto2]; exact hend2
    have hphase1 : phase inc.agreed (inc.proto ++ [.received x]) = phase inc.agreed inc.proto :=
      TcpLayerTopHandshakeSynSentDropSpec.phase_snoc_np hne inc.agreed inc.proto
    have hphase2 : phase inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
        phase inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopHandshakeSynRecvRstObs.phase_snoc_quiet inc.agreed _ tx hquiet
    simp only [hend2', hend1, Bool.false_eq_true, ↓reduceIte,
      show (extendLast inc1 (.entry (.sent tx more))).agreed = inc.agreed from rfl,
      show inc1.agreed = inc.agreed from rfl, hphase2, hphase1,
      show (extendLast inc1 (.entry (.sent tx more))).pair = inc1.pair from rfl] at hp ⊢
    rcases hopen with hph | ⟨hlisten, hactive⟩
    · simpa [hph] using hp
    · have recvCall (f : UserCall → Option Bool) :
          lastCall (entries inc1.log) f = lastCall (entries inc.log) f := by
        rw [hent1]
        simp [lastCall, List.reverse_append]
      have sentCall (f : UserCall → Option Bool) :
          lastCall (entries inc2.log) f = lastCall (entries inc1.log) f := by
        rw [hent2]
        simp [lastCall, List.reverse_append]
      have hlisten1 : listens inc1.log = false := by
        unfold listens
        rwa [recvCall]
      have hactive1 : activeOpen inc1.log = true := by
        unfold activeOpen
        rwa [recvCall]
      have hlisten2 : listens inc2.log = false := by
        unfold listens
        rw [sentCall]
        exact hlisten1
      have hactive2 : activeOpen inc2.log = true := by
        unfold activeOpen
        rw [sentCall]
        exact hactive1
      change listens (inc1.carried ++ inc1.own) = false at hlisten1
      change activeOpen (inc1.carried ++ inc1.own) = true at hactive1
      change listens ((extendLast inc1 (.entry (.sent tx more))).carried ++
        (extendLast inc1 (.entry (.sent tx more))).own) = false at hlisten2
      change activeOpen ((extendLast inc1 (.entry (.sent tx more))).carried ++
        (extendLast inc1 (.entry (.sent tx more))).own) = true at hactive2
      simpa [hlisten1, hactive1, hlisten2, hactive2] using hp
  have sameIss : (sndState inc2.agreed inc2.proto).iss = (sndState inc1.agreed inc1.proto).iss := by
    change (sndState inc.agreed inc2.proto).iss = (sndState inc.agreed inc1.proto).iss
    rw [hproto2, hproto1, TcpLayerTopHandshakeSynRecvRstRfc.sndState_snoc_rstTx (tsval := tsval)]
  have hre2 : IncReopens (ownConfig cfgOf nm) secret tolPpm (init ++ [inc2]) :=
    TcpLayerTopCloseReopen.incReopens_extendLast_nonToListen hR1 hnm1 hcs1
      (e := .entry (.sent tx more)) (t := t) hht1 rfl
      (fun _ _ impossible => nomatch impossible)
      (fun _ impossible => nomatch impossible) sameIss hok2
  have complete1 := TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne
    (nm := nm) (x := ⟨some inc.pair, none, .entry (.received x m)⟩) complete
    (fun _ impossible => nomatch impossible)
  have contextual2 := TcpLayerTopRecoverable.incOk_snoc_no_receive hR1 hnm1 hcs1
    (sentTag inc.pair tx more) (fun _ _ impossible => by simp [sentTag, entries] at impossible)
    complete1 hok2
  have hR2 := hostReads_snoc hR1 hnm1 hcs1 (sentTag inc.pair tx more) hht1 rfl htag rfl rfl
    (fun _ _ => by simp [EvOk, sentTag])
    (fun h0 => absurd (h0.symm.trans hend2) (by decide)) htcb
    complete1 (fun _ impossible => nomatch impossible)
    (TcpLayerTopRecoverable.HandoffIssChange.of_eq sameIss) contextual2 hre2
  have hL : (L ++ [ev1]) ++ [HostEv.conn nm (sentTag inc.pair tx more)] =
      L ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩,
            .conn nm ⟨some inc.pair, none, .entry (.sent tx more)⟩] := by
    simp [ev1, sentTag]
  have hcs2 : csSnoc cs1 nm init inc1 (sentTag inc.pair tx more).ev =
      (fun n => if n = nm then init ++ [inc2] else cs n) := by
    funext n
    by_cases hn : n = nm
    · simp [csSnoc, hn, inc2, sentTag]
    · simp [csSnoc, hn, cs1]
  refine ⟨?_, ?_, ?_, hproto2⟩
  · rw [← hL, ← hcs2]; exact hR2
  · rw [← hL, ← hcs2]; exact contextual2
  · rw [hent2, hent1]; exact hstep2.2

theorem connRst_hostReads_rstTx {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {t : Nat} {stamp : Option UInt32} {hold : UInt32 → Bool}
    {more : SendMore} {tsval : UInt32}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies)
    (hnm : nm ∈ names L) (hcs : cs nm = init ++ [inc])
    (hnet : network inc.pair = some net)
    (htime : ∀ ev ∈ L, ∀ te, ev.time = some te → te ≤ t)
    (hxt : x.t = t)
    -- The log before the arrival:
    (hend : ended inc.proto = false)
    (hnar : awaitingRstClose inc.proto = false)
    (hnpa : pendingAbort inc.agreed inc.proto = false)
    (hnla : lastAck inc.agreed inc.proto = false)
    (hntw : timeWait inc.agreed inc.proto = false)
    (hnab : (entries inc.log).any Entry.abortCall = false)
    (hnp : NoPendingEndpointObligations cfg inc.agreed (entries inc.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hph : phase inc.agreed inc.proto ≠ .start)
    (hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648)
    (hpath : ∀ e ∈ inc.proto, ∀ t0 n,
      (e = .pathMtuReduced t0 n ∨ e = .pathMtuConfirmed t0 n) → fixedHeaderLen + 12 ≤ n)
    (hpl0 : fixedHeaderLen + 12 ≤ (((cfgOf secret).of nm).pathVersion net.version).initialPathLimit)
    (hcap : ((cfgOf secret).of nm).maxSndWndCap = none)
    -- The arrival:
    (hchallenge : ChallengeArrivalOk ((cfgOf secret).of nm) cfg inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net ((cfgOf secret).of nm) inc.agreed inc.proto x)
    (hact : x.d.action = .replyRst)
    (hstamp : x.seg.header.flags.ack = false → ∀ e, stamp = some e → e ∈ x.seg.tsValues.map (·.1))
    (htsval : stamp.isSome = true →
      tsval = ((cfgOf secret).of nm).tsValue net x.seg.header.dstPort x.seg.header.srcPort t ∨
        (tsval = 0 ∧ tsOkNow inc.agreed inc.proto = false))
    (htsClock : stamp.isSome = true → tsval ≠ 0 →
      TsClockOk ((cfgOf secret).of nm).clock tolPpm (bytesSent inc.proto) mslMs)
    (hnc : crossingSynAck inc.proto x = false)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs L) inc.pair x.arrival (.tcb inc.pair))
    -- The reset:
    (hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y)
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow cfg (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L) :
    let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
    let tx := rstTx net x.seg t stamp hold (tsval := tsval)
    let inc2 : Inc Msg := extendLast inc1 (.entry (.sent tx more))
    let log' := L ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩,
      .conn nm ⟨some inc.pair, none, .entry (.sent tx more)⟩]
    let records' := fun n => if n = nm then init ++ [inc2] else cs n
    HostReads cfgOf secret tolPpm cfg log' records' cookies ∧
    inc2.Ok (ownConfig cfgOf nm) secret tolPpm cfg (hostStaleOffer log' records' nm inc2)
      (hostHandedOff log' records' nm inc2) ∧
    NoPendingEndpointObligations cfg inc.agreed (entries inc2.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
    inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
  exact connRst_hostReads_rstTx_of_tcb hR hnm hcs hnet htime hxt hend hnar hnpa hnla hntw
    hnab hnp (.inl hph) hflt hpath hpl0 hcap hchallenge hrecv hact (fun hp _ => absurd hp hph) hstamp htsval htsClock
    hnc hfits hretRoute hdispatch hhold hmore_loc hipf complete

/-- The bad-ACK arrival `x` and the reset `replyRstTx net x.seg t stamp hold`
that answers it, on the last log `inc` of record `nm`: the host's reading,
the extended log's correctness, and no pending endpoint obligation. -/
theorem connRst_hostReads_of_tcb {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {t : Nat} {stamp : Option UInt32} {hold : UInt32 → Bool}
    {more : SendMore}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies)
    (hnm : nm ∈ names L) (hcs : cs nm = init ++ [inc])
    (hnet : network inc.pair = some net)
    (htime : ∀ ev ∈ L, ∀ te, ev.time = some te → te ≤ t)
    (hxt : x.t = t)
    -- The log before the arrival:
    (hend : ended inc.proto = false)
    (hnar : awaitingRstClose inc.proto = false)
    (hnpa : pendingAbort inc.agreed inc.proto = false)
    (hnla : lastAck inc.agreed inc.proto = false)
    (hntw : timeWait inc.agreed inc.proto = false)
    (hnab : (entries inc.log).any Entry.abortCall = false)
    (hnp : NoPendingEndpointObligations cfg inc.agreed (entries inc.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hopen : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true)
    (hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648)
    (hpath : ∀ e ∈ inc.proto, ∀ t0 n,
      (e = .pathMtuReduced t0 n ∨ e = .pathMtuConfirmed t0 n) → fixedHeaderLen + 12 ≤ n)
    (hpl0 : fixedHeaderLen + 12 ≤ (((cfgOf secret).of nm).pathVersion net.version).initialPathLimit)
    (hcap : ((cfgOf secret).of nm).maxSndWndCap = none)
    -- The arrival:
    (hchallenge : ChallengeArrivalOk ((cfgOf secret).of nm) cfg inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net ((cfgOf secret).of nm) inc.agreed inc.proto x)
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hoff : stamp.isSome = true → tsOkNow inc.agreed inc.proto = false)
    (hnc : crossingSynAck inc.proto x = false)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs L) inc.pair x.arrival (.tcb inc.pair))
    -- The reset:
    (hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y)
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow cfg (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L) :
    let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
    let tx := replyRstTx net x.seg t stamp hold
    let inc2 : Inc Msg := extendLast inc1 (.entry (.sent tx more))
    let log' := L ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩,
      .conn nm ⟨some inc.pair, none, .entry (.sent tx more)⟩]
    let records' := fun n => if n = nm then init ++ [inc2] else cs n
    HostReads cfgOf secret tolPpm cfg log' records' cookies ∧
    inc2.Ok (ownConfig cfgOf nm) secret tolPpm cfg (hostStaleOffer log' records' nm inc2)
      (hostHandedOff log' records' nm inc2) ∧
    NoPendingEndpointObligations cfg inc.agreed (entries inc2.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
    inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
  rw [← TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t stamp hold hack]
  exact connRst_hostReads_rstTx_of_tcb hR hnm hcs hnet htime hxt hend hnar hnpa hnla hntw hnab hnp hopen hflt hpath hpl0 hcap hchallenge hrecv hact
    (fun _ hs => by simp [Segment.isInitialSyn, hack] at hs)
    (fun h => by rw [hack] at h; cases h)
    (fun present => .inr ⟨rfl, hoff present⟩) (fun _ h => (h rfl).elim) hnc hfits hretRoute hdispatch hhold hmore_loc hipf complete
theorem connRst_hostReads {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {t : Nat} {stamp : Option UInt32} {hold : UInt32 → Bool}
    {more : SendMore}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies)
    (hnm : nm ∈ names L) (hcs : cs nm = init ++ [inc])
    (hnet : network inc.pair = some net)
    (htime : ∀ ev ∈ L, ∀ te, ev.time = some te → te ≤ t)
    (hxt : x.t = t)
    -- The log before the arrival:
    (hend : ended inc.proto = false)
    (hnar : awaitingRstClose inc.proto = false)
    (hnpa : pendingAbort inc.agreed inc.proto = false)
    (hnla : lastAck inc.agreed inc.proto = false)
    (hntw : timeWait inc.agreed inc.proto = false)
    (hnab : (entries inc.log).any Entry.abortCall = false)
    (hnp : NoPendingEndpointObligations cfg inc.agreed (entries inc.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hph : phase inc.agreed inc.proto ≠ .start)
    (hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648)
    (hpath : ∀ e ∈ inc.proto, ∀ t0 n,
      (e = .pathMtuReduced t0 n ∨ e = .pathMtuConfirmed t0 n) → fixedHeaderLen + 12 ≤ n)
    (hpl0 : fixedHeaderLen + 12 ≤ (((cfgOf secret).of nm).pathVersion net.version).initialPathLimit)
    (hcap : ((cfgOf secret).of nm).maxSndWndCap = none)
    -- The arrival:
    (hchallenge : ChallengeArrivalOk ((cfgOf secret).of nm) cfg inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net ((cfgOf secret).of nm) inc.agreed inc.proto x)
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hoff : stamp.isSome = true → tsOkNow inc.agreed inc.proto = false)
    (hnc : crossingSynAck inc.proto x = false)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs L) inc.pair x.arrival (.tcb inc.pair))
    -- The reset:
    (hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y)
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow cfg (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L) :
    let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
    let tx := replyRstTx net x.seg t stamp hold
    let inc2 : Inc Msg := extendLast inc1 (.entry (.sent tx more))
    let log' := L ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩,
      .conn nm ⟨some inc.pair, none, .entry (.sent tx more)⟩]
    let records' := fun n => if n = nm then init ++ [inc2] else cs n
    HostReads cfgOf secret tolPpm cfg log' records' cookies ∧
    inc2.Ok (ownConfig cfgOf nm) secret tolPpm cfg (hostStaleOffer log' records' nm inc2)
      (hostHandedOff log' records' nm inc2) ∧
    NoPendingEndpointObligations cfg inc.agreed (entries inc2.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
    inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
  exact connRst_hostReads_of_tcb hR hnm hcs hnet htime hxt hend hnar hnpa hnla hntw
    hnab hnp (.inl hph) hflt hpath hpl0 hcap hchallenge hrecv hact hack hoff
    hnc hfits hretRoute hdispatch hhold hmore_loc hipf complete


end TcpLayerTopHandshakeConnRstLog
