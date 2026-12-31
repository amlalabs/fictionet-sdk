import FictionetLayerTcp
import TcpLayer.Lemmas.Handshake.OpenedActively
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
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.Host.ReadsSwap
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.SynTrace
import TcpLayer.Lemmas.Cookie.Tag

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the log side and the host's reading

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN,ACK>` whose ACK
acknowledges our SYN moves the connection to ESTABLISHED. The record's last
log takes the processed arrival and its reactions (`estBurst`: an RTT sample,
the congestion values, an urgent report), and from then on it is read under
the `Agreed` `a'` the peer's `<SYN,ACK>` fixes (`synAckInc`).

* `synAck_trace`: the endpoint rules of the log after the `<SYN,ACK>` under
  `a'`: `endpointTraceUntimed_agreed_of_peerSyn_none` reads the SYN-SENT log
  under `a'`, `validTraceUntimed_snoc_rx` takes the arrival, and
  `endpointTraceUntimed_and_noPending_est_rx` the burst.
* `synAck_hostReads`: the host reads its events with that log
  (`hostReads_agreed_swap`, then `hostReads_proc_burst` on the swapped
  record).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentAgreedEventCommon
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The endpoint log -/

/-- The SYN-SENT log `tr`, read under `a` and meeting the endpoint rules with
no obligation pending, takes the processed `<SYN,ACK>` `x` and its burst and
meets the endpoint rules under the `Agreed` `a'` the `<SYN,ACK>` fixes.
`hag` and `hrecv` are the agreement and the receive decision of the
`<SYN,ACK>`; `hest` that it establishes the connection (RFC 9293 section
3.10.7.3); the window, RTT and urgent inputs are those of
`endpointTraceUntimed_and_noPending_est_rx`. -/
theorem synAck_trace {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a a' : Agreed)
    (tr : List (Entry Msg)) (reopened : Bool) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hps : peerSyn (proj tr) = none)
    (hclk : a'.tsOk = true →
      (txs (proj tr)).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (cfgOf secret).clock tolPpm (bytesSent (proj tr)) mslMs)
    (hph : phase a (proj tr) = .synSent)
    (hended : ended (proj tr) = false)
    (hawait : awaitingRstClose (proj tr) = false)
    (hpab : pendingAbort a (proj tr) = false)
    (hnab : tr.any Entry.abortCall = false)
    (hno_loss : ∀ e ∈ tr, ∀ ti y, e ≠ Entry.lossDetected ti y)
    (ht : ∀ e ∈ tr, e.time ≤ x.t)
    (hact : x.d.action = .process)
    (hact_open : x.d.activeOpen = true)
    (hreopen : x.d.reopen = false)
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a' tr x)
    (hloc : m.localAddress = net.localAddress)
    (hrr : x.arrival.returnRoute = none)
    (hports : ConnectionPortsOk (proj tr ++ [.received x]))
    (hcap : ∀ cap, (cfgOf secret).maxSndWndCap = some cap →
      (sndState a' (proj tr ++ [.received x])).maxWnd ≤ cap)
    (hag : AgreedOk net.version (cfgOf secret).rcvShiftWanted (proj tr ++ [.received x]) a')
    (hrecv : RecvOk net (cfgOf secret) a' (proj tr) x)
    (hest : established a' (proj tr ++ [.received x]) = true)
    (hcg_iw : cg.cwnd ≤ initialWindow cg.smss)
    (hcg_sl : synLost (proj tr ++ [.received x]) = true → cg.cwnd ≤ cg.smss)
    (hcg_smss : cg.smss ≤ smssCap (cfgOf secret) net a'
      ((tr ++ [.received x m]) ++ (match rtt with | none => [] | some r => [.rtt x.t r])))
    (hrtt_some : ∀ r, rtt = some r →
      acksNew a' (proj tr) x = true ∧
      ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
          streamSend a' (proj (tr.take i)) s.seg = true ∧
          (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
            lt32 y (sndState a' (proj tr ++ [.received x])).una = true) ∧
          r = x.t - s.t ∧ sentOnce a' tr i s) ∨
       (tsOkNow a' (proj tr ++ [.received x]) = true ∧
        ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧ r = ticks.toNat)))
    (hrtt_none : rtt = none →
      ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
        (cookie = false ∨ s.seg.header.flags.syn = false) →
        streamSend a' (proj (tr.take i)) s.seg = true → sentOnce a' tr i s →
        RttSamplingPossible a' (tr ++ [.received x m]) i tr.length →
        ¬ (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
          lt32 y (sndState a' (proj tr ++ [.received x])).una = true))
    (hurg_some : ∀ n, urg = some n →
      (peerFinSeq a' (proj tr)).isNone = true ∧
      let consumed := (receivedStream tr).length
      ∃ uOff, rxUrgentOffset a' (proj tr) x = some uOff ∧ consumed < uOff ∧
        (match rcvUpOffset a' (proj tr) with
         | none => true
         | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
        n = uOff - consumed)
    (hurg_none : urg = none →
      (peerFinSeq a' (proj tr)).isNone = true →
      let consumed := (receivedStream tr).length
      ∀ uOff, rxUrgentOffset a' (proj tr) x = some uOff → consumed < uOff →
      (match rcvUpOffset a' (proj tr) with
       | none => true
       | some v => decide (v ≤ consumed) || decide (v < uOff)) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a' (tr ++ estBurst Msg x m rtt cg urg) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a' (tr ++ estBurst Msg x m rtt cg urg) reopened (cookie := cookie) := by
  have hnp : NoProc (proj tr) :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none htr.events_ok hps
  obtain ⟨htr', hno'⟩ :=
    TcpLayerTopHandshakeSynSentAgreed.endpointTraceUntimed_agreed_of_peerSyn_none cfgOf secret net
      tolPpm cfg a a' reopened htr hno hps hclk
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a' (proj tr ++ [.received x]) :=
    TcpLayerTopHandshakePreEstRxTrace.validTraceUntimed_snoc_rx cfgOf secret net tolPpm a'
      (proj tr) x htr'.2.2.2.2.1 (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj ht)
      hended hawait (by rw [pendingAbort_agreed a' a hnp]; exact hpab) (lastAck_false a' hnp)
      (timeWait_false a' hnp) hports hcap hag hrecv
  have hop : openedActively tr = true :=
    TcpLayerTopHandshakeSynSentSynTrace.openedActively_of_phase_synSent htr hps hph hended
  exact TcpLayerTopHandshakeEstRxTrace.endpointTraceUntimed_and_noPending_est_rx cfgOf secret net
    tolPpm cfg a' tr reopened x m rtt cg urg htr' hno' ht (established_false a' hnp)
    (timeWait_false a' hnp) hest (by rw [← phase_agreed a a' hnp, hph]; decide) hnab hno_loss hact
    (fun _ _ => ⟨hact_open.trans hop.symm, by
      rw [hreopen, TcpLayerTopCloseArriveReopenRfc.not_all_settings_of_openedActively hop,
        Bool.and_false]⟩)
    hchallenge hloc hrr hvalid' hcg_iw hcg_sl hcg_smss hrtt_some hrtt_none hurg_some hurg_none

/-! ## The host's reading -/

/-- The burst after the `.received` entry: reactions of the record. -/
theorem estTail_react (t : Nat) (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    ∀ e ∈ estTail Msg t rtt cg urg,
      TcpLayerTopDataGeneralGoReads.ReactEntry e ∧ e.time = t := by
  cases rtt <;> cases urg <;>
    simp [estTail, TcpLayerTopDataGeneralGoReads.ReactEntry, Entry.time]

/-- The host reads the `<SYN,ACK>` and its burst into the record's last log,
read from then on under `a'`. `hrest`: the host events after the arrival's
are the burst's reactions, on record `nm`. `htr`: the endpoint rules of the
new log (`synAck_trace`). -/
theorem synAck_hostReads {rb : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {rest : List (CallsEv Msg)} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (a' : Agreed)
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hnm : nm ∈ names (toHostLog l))
    (hcs : cs nm = init ++ [inc])
    (hstart : inc.start = .fresh ∨ inc.start = .listen)
    (hnp : NoProc inc.proto)
    (hend : ended inc.proto = false)
    (hph : phase inc.agreed inc.proto ≠ .start)
    (htime : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hact : x.d.action = .process)
    (hrest : toHostLog rest = (estTail Msg x.t rtt cg urg).map fun e =>
      HostEv.conn nm (TcpLayerTopDataGeneralGoReads.reactTag e))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (htr : ∀ net, network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf (rb nm) deviceMtu) key net 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg urg) inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc)
        (inc.own.any Ev.isRebuilt)) :
    HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ TcpLayerTopDataGeneralProcEvs.procEv nm inc.pair x m :: rest))
      (Function.update cs nm (init ++ [synAckInc inc a' x m rtt cg urg])) (tcpCookieTags cookieKey) := by
  have hsw := TcpLayerTopHandshakeHostReadsSwap.hostReads_agreed_swap a' hR hnm hcs hstart hnp
    (fun net hnet => by
      obtain ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, h8, -⟩, -⟩ := htr net hnet
      rw [TcpLayerTopDataRfc.proj_append] at h8
      exact TcpLayerTopHandshakeSynSentAgreed.tsClockClause_append _ _ h8)
  have hcsn : TcpLayerTopHandshakeHostReadsSwap.swapCs cs nm init inc a' nm =
      init ++ [{ inc with agreed := a' }] := by
    unfold TcpLayerTopHandshakeHostReadsSwap.swapCs; simp
  have hph' : phase a' inc.proto ≠ .start := by
    rw [← phase_agreed inc.agreed a' hnp]; exact hph
  have step := TcpLayerTopDataGeneralGoReads.hostReads_proc_burst (cookieKey := cookieKey) (deviceMtu := deviceMtu) (inc := { inc with agreed := a' })
    (es := estTail Msg x.t rtt cg urg) hsw hnm hcsn hend hph' htime hact
    (estTail_react x.t rtt cg urg) hrest hfits
    (by rw [TcpLayerTopHandshakeHostReadsSwap.held_swap a' hcs hnp]; exact hdispatch)
    complete
    (fun net hnet => by
      have h := htr net hnet
      rw [TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons] at h
      have quiet : NoProc (proj (entries inc.log)) := hnp
      have offered := h.congr_staleOffer (s₂ := hostStaleOffer (toHostLog l) (TcpLayerTopHandshakeHostReadsSwap.swapCs cs nm init inc a') nm { inc with agreed := a' }) (fun i y more got dropped => by
        exfalso
        by_cases before : i < (entries inc.log).length
        · rw [List.take_append_of_le_length (Nat.le_of_lt before)] at dropped
          have q := TcpLayerTopHandshakeSynSentAgreedRttFns.noProc_take quiet i
          simp [isTwSynDrop, timeWait_false a' q] at dropped
        · rw [List.getElem?_append_right (Nat.le_of_not_lt before)] at got
          cases offset : i - (entries inc.log).length with
          | zero =>
            simp only [offset, List.getElem?_cons_zero, Option.some.injEq] at got
            obtain ⟨rfl, rfl⟩ := Entry.received.inj got
            simp [isTwSynDrop, hact] at dropped
          | succ k =>
            simp only [offset, List.getElem?_cons_succ] at got
            have member := List.mem_of_getElem? got
            have reaction := (estTail_react x.t rtt cg urg _ member).1
            simp [TcpLayerTopDataGeneralGoReads.ReactEntry] at reaction)
      exact offered.replace_isnClockDrivenOk (fun _ ck => h.isnClockDrivenOk
        (TcpLayerTopFrameHostNoProcAgreed.hostHandedOff_false_of_noProc hnp) ck))
  have hinc : TcpLayerTopDataGeneralGoLog.procInc { inc with agreed := a' }
      (Entry.received x m :: estTail Msg x.t rtt cg urg) = synAckInc inc a' x m rtt cg urg := by
    unfold TcpLayerTopDataGeneralGoLog.procInc synAckInc
    rw [TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons]
  have hfun : Function.update (TcpLayerTopHandshakeHostReadsSwap.swapCs cs nm init inc a') nm
        (init ++ [synAckInc inc a' x m rtt cg urg]) =
      Function.update cs nm (init ++ [synAckInc inc a' x m rtt cg urg]) := by
    funext n
    by_cases hn : n = nm
    · subst hn; simp only [Function.update_self]
    · simp only [Function.update_of_ne hn, TcpLayerTopHandshakeHostReadsSwap.swapCs, hn,
        ↓reduceIte]
  rw [hinc, hfun] at step
  exact step

end TcpLayerTopHandshakeSynSentEstHost

#print axioms TcpLayerTopHandshakeSynSentEstHost.synAck_trace
#print axioms TcpLayerTopHandshakeSynSentEstHost.estTail_react
#print axioms TcpLayerTopHandshakeSynSentEstHost.synAck_hostReads
