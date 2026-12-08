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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Reopen.ArrivePhase3ReopenTaken
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralReopenRetained
import TcpLayer.Lemmas.Close.Arrive.Rfc.HostReadsSnocReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.NoRoom.RestoreRowOf
import TcpLayer.Lemmas.Close.Arrive.Tw.NoRoom.RowMatchesIncNoRoom
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.Endpoint.Core.EndpointSnocTwCore
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.ValidTrace
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Conn.Rst.Host
import TcpLayer.Lemmas.Handshake.Conn.Rst.Log
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Resumed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Endpoint
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Match
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace.ConnRstAfter
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Ports
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Send.Endpoint.EndpointTraceUntimedAndNoPendingSnocSent
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopFrame (Fld Obs Part RxQuiet TxQuiet appendOwn_agreed appendOwn_start)
open TcpLayerTopHandshakeSynRecvEndNextResumed (restoredRow)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwNoRoom

section reads
open TcpLayerTopRecoverable (extendLast csSnoc sentTag hostReads_snoc current_last total
  hostReads_entries_ports_localAddr entries_time_le_of_hostReads)
open TcpLayerTopHandshakeSynRecvRstRfc (rstTx rstLen rstLen_le rstTx_fields rstTx_flags)
open TcpLayerTopHandshakeConnRstLog (lastRxTsVals_snoc_received)
open TcpLayerTopRowPath (pathLimit_ge_of)

/-- The core of `TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx` with the
arrival's protocol and endpoint logs (`hv1`, `htr1`) and the reset's TIME-WAIT and
LAST-ACK premises taken as given, so it serves a live TIME-WAIT record: the host's
reading after the arrival `x` (`replyRst`) and its reset `rstTx`. -/
theorem connRst_hostReads_core {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {t : Nat} {stamp : Option UInt32} {hold : UInt32 → Bool}
    {more : SendMore} {tsval : UInt32}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    (hnm : nm ∈ names L) (hcs : cs nm = init ++ [inc])
    (hnet : network inc.pair = some net)
    (htime : ∀ ev ∈ L, ∀ te, ev.time = some te → te ≤ t)
    (hxt : x.t = t)
    -- The log before the arrival:
    (hend : ended inc.proto = false)
    (hnla : ¬ (lastAck inc.agreed (inc.proto ++ [.received x]) = true ∧
      ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true))
    (hntw : ¬ (timeWait inc.agreed (inc.proto ++ [.received x]) = true ∧
      twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs ≤ t))
    (hnab : (entries inc.log).any Entry.abortCall = false)
    (hnp : NoPendingEndpointObligations cfg inc.agreed (entries inc.log) inc.start.isReopened)
    (hph : phase inc.agreed inc.proto ≠ .start)
    (hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648)
    (hpath : ∀ e ∈ inc.proto, ∀ t0 n,
      (e = .pathMtuReduced t0 n ∨ e = .pathMtuConfirmed t0 n) → fixedHeaderLen + 12 ≤ n)
    (hpl0 : fixedHeaderLen + 12 ≤ ((cfgOf secret).pathVersion net.version).initialPathLimit)
    (hports_all : ∀ pe ∈ inc.proto.filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (x.seg.header.dstPort, x.seg.header.srcPort))
    (hv1 : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed (inc.proto ++ [.received x]))
    (htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed
      (entries inc.log ++ [.received x m]) inc.start.isReopened)
    -- The arrival:
    (hact : x.d.action = .replyRst)
    (hstamp : x.seg.header.flags.ack = false → ∀ e, stamp = some e → e ∈ x.seg.tsValues.map (·.1))
    (htsval : stamp.isSome = true →
      tsval = (cfgOf secret).tsValue net x.seg.header.dstPort x.seg.header.srcPort t ∨
        (tsval = 0 ∧ tsOkNow inc.agreed (inc.proto ++ [.received x]) = false))
    (htsClock : stamp.isSome = true → tsval ≠ 0 →
      TsClockOk (cfgOf secret).clock tolPpm (bytesSent inc.proto) mslMs)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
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
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r) :
    let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
    let tx := rstTx net x.seg t stamp hold (tsval := tsval)
    let inc2 : Inc Msg := extendLast inc1 (.entry (.sent tx more))
    HostReads cfgOf secret tolPpm cfg
      (L ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩,
             .conn nm ⟨some inc.pair, none, .entry (.sent tx more)⟩])
      (fun n => if n = nm then init ++ [inc2] else cs n) ∧
    inc2.Ok cfgOf secret tolPpm cfg ∧
    NoPendingEndpointObligations cfg inc.agreed (entries inc2.log) inc.start.isReopened ∧
    inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
  intro inc1 tx inc2
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have hinc_mem : inc ∈ cs nm := by rw [hcs]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hinc_mem
  rw [hnet] at hnet0; obtain rfl := Option.some.inj hnet0
  have hht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t := htime
  -- Times.
  have htime_tr : ∀ y ∈ entries inc.log, y.time ≤ x.t := by
    intro y hy; rw [hxt]; exact entries_time_le_of_hostReads hR hht hnm inc hinc_mem y hy
  have htime_proto : ∀ ev ∈ inc.proto, ev.time ≤ x.t := by
    intro ev hev; rw [hxt]
    exact Uniq.proto_event_time_le hR hht hnm hinc_mem hev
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
    intro pe hpe
    rw [List.filterMap_append, List.mem_append] at hpe
    rcases hpe with hpe | hpe
    · exact hports_all pe hpe
    · simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hpe
      exact hpe
  have hpl : rstLen stamp (tsval := tsval) ≤
      pathLimit ((cfgOf secret).pathVersion net.version) (inc.proto ++ [.received x]) :=
    Nat.le_trans (rstLen_le stamp (tsval := tsval)) (pathLimit_ge_of _ _ _ hpl0 (fun e he t0 n hn => by
      rcases List.mem_append.mp he with he | he
      · exact hpath e he t0 n hn
      · simp only [List.mem_singleton] at he; subst he; rcases hn with h0 | h0 <;> cases h0))
  have hv2 : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed
      ((inc.proto ++ [.received x]) ++ [.sent tx]) :=
    TcpLayerTopHandshakeSynRecvRstRfc.validTraceUntimed_snoc_rstTxWithTimestamp cfgOf secret net tolPpm
      inc.agreed (inc.proto ++ [.received x]) x.seg t stamp hold (owedReplies inc.agreed inc.proto) []
      hv1
      (fun ev hev => by
        rcases List.mem_append.mp hev with hev | hev
        · rw [← hxt]; exact htime_proto ev hev
        · simp only [List.mem_singleton] at hev; subst hev; exact Nat.le_of_eq hxt)
      hend1 hnar1 (TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx inc.agreed inc.proto x)
      hnla hntw
      howed1 (fun hno e he => by rw [lastRxTsVals_snoc_received]; exact hstamp hno e he)
      hhold hports_rst tsval hpl htsval
      (fun present nonzero => by
        rw [TcpLayerTopHandshakeConnRstLog.bytesSent_snoc_received]; exact htsClock present nonzero)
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
  have hnp1 : NoPendingEndpointObligations cfg inc.agreed (entries inc.log ++ [.received x m])
      inc.start.isReopened :=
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
    (reopened := inc.start.isReopened) net (cfgOf secret) cfg inc.agreed
    (entries inc.log ++ [.received x m]) x.seg t stamp hold more (tsval := tsval) hR1ok hLRok hmore_net
    hipf hlocAddr
  have hstep2 := TcpLayerTopTimersSendEndpoint.endpointTraceUntimed_and_noPending_snoc_sent cfgOf
    secret net tolPpm cfg inc.agreed (entries inc.log ++ [.received x m]) inc.start.isReopened tx more
    htr1 hnp1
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
    hobl
    (by
      intro synAck
      have noSyn := (rstTx_flags net x.seg t stamp hold (tsval := tsval)).2.1
      simp [tx, Segment.isSynAck, noSyn] at synAck)
    (by
      intro initial
      have noSyn := (rstTx_flags net x.seg t stamp hold (tsval := tsval)).2.1
      simp [tx, Segment.isInitialSyn, noSyn] at initial)
  -- The extended logs are correct for their pair.
  have hok1 : inc1.Ok cfgOf secret tolPpm cfg := by
    refine ⟨net, hnet, fun e0 he0 => ?_, by rw [hent1]; exact htr1⟩
    simp only [inc1, List.mem_append, List.mem_singleton] at he0
    rcases he0 with he0 | rfl
    · exact hown0 e0 he0
    · trivial
  have hok2 : inc2.Ok cfgOf secret tolPpm cfg := by
    refine ⟨net, hnet, fun e0 he0 => ?_, by rw [hent2, hent1]; exact hstep2.1⟩
    simp only [inc2, inc1, extendLast, List.mem_append, List.mem_singleton] at he0
    rcases he0 with (he0 | rfl) | rfl
    · exact hown0 e0 he0
    · trivial
    · trivial
  -- The host's reading, one event at a time.
  have hre1 : IncReopens cfgOf secret tolPpm (init ++ [inc1]) :=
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
  have hR1 := TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received hR hnm hcs hend hph
    (fun ev hev te hte => by rw [hxt]; exact htime ev hev te hte) hok1 hfits
    ⟨by rw [hact]; decide, by rw [hact]; decide⟩ hre1 hdispatch
  dsimp only at hR1
  -- The reset, appended to the arrival's log.
  let ev1 : HostEv Msg := .conn nm ⟨some inc.pair, none, .entry (.received x m)⟩
  let cs1 : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc1] else cs n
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
    exact TcpLayerTopHandshakeSynRecvRstRfc.ended_snoc_rstTx net x.seg t stamp hold (tsval := tsval) _ hend1
      hnar1
  have hph1 : phase inc.agreed (inc.proto ++ [.received x]) ≠ .start := by
    rw [TcpLayerTopHandshakeSynSentDropSpec.phase_snoc_np hne]; exact hph
  have hph2 : phase inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) ≠ .start := by
    rw [TcpLayerTopHandshakeSynRecvRstObs.phase_snoc_quiet inc.agreed _ tx hquiet]; exact hph1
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
    have hb2 : (phase inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) == Phase.start) = false :=
      beq_false_of_ne hph2
    have hb1 : (phase inc.agreed (inc.proto ++ [.received x]) == Phase.start) = false :=
      beq_false_of_ne hph1
    simp only [hend2', hend1, Bool.false_eq_true, ↓reduceIte,
      show (extendLast inc1 (.entry (.sent tx more))).agreed = inc.agreed from rfl,
      show inc1.agreed = inc.agreed from rfl, hb1, hb2,
      show (extendLast inc1 (.entry (.sent tx more))).pair = inc1.pair from rfl] at hp ⊢
    exact hp
  have hre2 : IncReopens cfgOf secret tolPpm (init ++ [inc2]) :=
    TcpLayerTopCloseReopen.incReopens_extendLast_nonToListen hR1 hnm1 hcs1
      (e := .entry (.sent tx more)) (t := t) hht1 rfl
      (fun r m0 h0 => by cases h0)
      (fun t0 h0 => by cases h0)
      (by
        show (sndState inc.agreed inc2.proto).iss = (sndState inc.agreed inc1.proto).iss
        rw [hproto2, hproto1, TcpLayerTopHandshakeSynRecvRstRfc.sndState_snoc_rstTx (tsval := tsval)])
      hok2
  have hR2 := hostReads_snoc hR1 hnm1 hcs1 (sentTag inc.pair tx more) hht1 rfl htag rfl rfl
    (fun _ _ => by simp [EvOk, sentTag])
    (fun h0 => absurd (h0.symm.trans hend2) (by decide)) htcb hok2 hre2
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
  refine ⟨?_, hok2, ?_, hproto2⟩
  · rw [← hL, ← hcs2]; exact hR2
  · rw [hent2, hent1]; exact hstep2.2

end reads

section host
open TcpLayerTopFrameHost TcpLayerTopFrameHostDue TcpLayerTopFrameHostRows
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime TcpLayerTopDataGeneralProcEvs
open TcpLayerTopHandshakeConnRstHost
open TcpLayerTopHandshakeConnRstStep (rstInc ackDeadlines_snoc_rst)
open TcpLayerTopHandshakeSynRecvRstRfc (rstTx)
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)}
  {tq : Nat} {at_ : Usize} {row c : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

theorem noRoom_step_rel
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {stamp : Option UInt32} {hold : UInt32 → Bool} {more : SendMore}
    {item : Owed} {tsval : UInt32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .TimeWait) (R : RestoreRow row c)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hph : phase inc.agreed inc.proto ≠ .start)
    (hnet : network inc.pair = some net)
    -- The arrival:
    (hact : x.d.action = .replyRst)
    (hstamp : x.seg.header.flags.ack = false → ∀ e, stamp = some e → e ∈ x.seg.tsValues.map (·.1))
    (htsval : stamp.isSome = true →
      tsval = (tcpLocalConfigOf config.receive_bytes key).tsValue net x.seg.header.dstPort
        x.seg.header.srcPort ((tcpHostForm config.receive_bytes key).clock l now) ∨
        (tsval = 0 ∧ tsOkNow inc.agreed (inc.proto ++ [.received x]) = false))
    (htsClock : stamp.isSome = true → tsval ≠ 0 →
      TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0 (bytesSent inc.proto) mslMs)
    (hnc : crossingSynAck inc.proto x = false)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hports_all : ∀ pe ∈ inc.proto.filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (x.seg.header.dstPort, x.seg.header.srcPort))
    (hv1 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (inc.proto ++ [.received x]))
    (htr1 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log ++ [.received x m]) inc.start.isReopened)
    (hnlaT : ¬ (lastAck inc.agreed (inc.proto ++ [.received x]) = true ∧
      ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true))
    (hntwT : ¬ (timeWait inc.agreed (inc.proto ++ [.received x]) = true ∧
      twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs ≤
        (tcpHostForm config.receive_bytes key).clock l now))
    -- The reset:
    (hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y)
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    -- The host after `owe_with_ts`:
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
      ((owedLaw laws).view s.owed).length]? = some item)
    (hitem : OwedItemMatches item (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold
        (tsval := tsval)) more))
    (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hcn : c.now.val ≤ s'.clock.val)
    (anchor : twAnchor inc.agreed ((inc.proto ++ [.received x]) ++ [.sent (rstTx net x.seg
      ((tcpHostForm config.receive_bytes key).clock l now) stamp hold (tsval := tsval))]) =
        twAnchor inc.agreed inc.proto)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c))
    -- The state-specific match of the row against its log after the arrival and the reset:
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [.connRstOwe ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
        inc.pair x m (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold
          (tsval := tsval)) more])
      (slotRecordId at_ row) c
      (rstInc inc x m (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now)
        stamp hold (tsval := tsval)) more))
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let tx := rstTx net x.seg t stamp hold (tsval := tsval)
    let ev : CallsEv Msg := .connRstOwe t (slotRecordId at_ row) inc.pair x m tx more
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    ∃ cs' : Nat → List (Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ [ev]) ∧ NotBeforeInv mem laws s' cs' (l ++ [ev]) ∧
      DueInv mem laws s' cs' (l ++ [ev]) ∧
      cs' (slotRecordId at_ row) = init ++ [rstInc inc x m tx more] ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  intro r t tx ev
  set nm := slotRecordId at_ row with hnm_def
  have hclk := hrel.clock_inv
  have hq_inv := hrel.host_queue
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max (callTime now) s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val := hclk.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes key).latest l) = max (callTime now) s.clock.val
    rw [hlat]
  have hxt' : x.t = t := hxt
  have hle_l : r.latest l ≤ t := latest_le_clock l now
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hs'_clk_t : s'.clock.val = t := by rw [hs'_clk, ht_val]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro hiss_some
    have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
    have hiss_le : row.send.iss.val ≤ row.send.una.val := hwf0.iss_le_una
    have huna_le : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf0.una_le_next hwf0.next_le_max
    have hmax_le : row.send.max.val - row.send.una.val ≤ 1073741826 := (span_of_room hwf0.send_room)
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im).1
      rw [hnone] at hiss_some; cases hiss_some
  have htime_L : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ t :=
    fun e he te hte => Nat.le_trans (hclk.host_time_le e he te hte) hnow_le_t
  obtain ⟨hR'0, -, -, hproto2⟩ := connRst_hostReads_core
    (stamp := stamp) (hold := hold) (more := more) (tsval := tsval)
    hR hmatch0.in_names hcs_nm hnet htime_L hxt' hmatch0.not_ended hnlaT hntwT hmatch0.no_abort_call
    hmatch0.no_pending_obl hph hflt hmatch0.path_room
    (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen])
    hports_all hv1 htr1 hact hstamp htsval htsClock hfits hdispatch hhold hmore_loc hipf
  set inc2 := rstInc inc x m tx more with hinc2_def
  have hproto2' : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := hproto2
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [toHostLog_append, toHostLog_connRst]; exact hR'0
  -- The record's log after the step, read against the log before it.
  have hquiet_tx := TcpLayerTopHandshakeSynRecvRstObs.quietRst_rstTx net x.seg t stamp hold (tsval := tsval)
  obtain ⟨howed2, -, -, -, hsnd2⟩ := TcpLayerTopHandshakeSynRecvRstTrace.connRst_after_rstTx net inc.agreed
    inc.proto x t stamp hold _ rfl hmatch0.no_owed_rst hact hmatch0.not_ended (tsval := tsval)
  have hsnd1 := TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed inc.proto
  have hsyns : crossingSyns inc2.proto = false →
      (∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc2.proto, ∀ s2 ∈ peerSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    rw [hproto2', TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
      TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem
  have hlive : row.state ≠ .Closed := by rw [hst]; intro h1; cases h1
  have clive : c.state ≠ .Closed := by rw [R.state]; intro h1; cases h1
  have H : SlotStep mem laws s s' cs cs' l [ev] x.t at_ row c init inc inc2 :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other,
      generation_eq := R.generation, cs_nm := hcs_nm, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn => ite_eq_right hn,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := hmatch0, quiet := quietOf_connRst (show tx.t = x.t from hxt'.symm),
      clk_le := by rw [hs'_clk]; omega,
      reports_owed := fun h0 => by rw [hs'_rep]; exact h0 }
  -- `ClockInv`.
  have hev_time : ev.time = some t := rfl
  have hlat' : r.latest (l ++ [ev]) = t := latest_snoc_at hle_l hev_time
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc hclk.non_decreasing
      (fun e0 he0 te hte => time_le_clock_of_mem (receiveBytes := config.receive_bytes) (key := key)
        now he0 hte)
      (fun te hte => by simp only [hev_time, Option.some.injEq] at hte; exact hte.symm)
  have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) := by
    refine hclk.frame [.log, .clock, .owed, .owedLen, .rows] ?_ ?_
    · clock_same
      case clockLe => rw [hs'_clk]; omega
    · clock_rest
      case clock_lt_far => rw [hs'_clk_t, ht_val]; exact hclk.call_max_lt_far now
      case owed_cap_pos => rw [hs'_cap]; exact hclk.owed_cap_pos
      case owed_cap_ok => rw [hs'_cap]; exact hclk.owed_cap_ok
      case owed_start_lt => rw [hs'_cap, hs'_start]; exact hclk.owed_start_lt
      case non_decreasing => exact hnd'
      case clock_eq => rw [hs'_clk_t, hlat']
      case host_time_le =>
        intro e0 he0 ta hta
        rw [toHostLog_append, List.mem_append] at he0
        rcases he0 with he0 | he0
        · exact Nat.le_trans (hclk.host_time_le e0 he0 ta hta) (by rw [hs'_clk]; omega)
        · rw [time_of_quiet H.quiet e0 he0 ta hta, hxt', hs'_clk_t]
      case owed_len_le => rw [hs'_cap, hs'_len]; omega
      case row_now_le =>
        intro i r0 hs0
        rcases slot_after H i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact hcn
        · exact Nat.le_trans (hclk.row_now_le i r0 hs) (by rw [hs'_clk]; omega)
      case row_ecn_hold_clock =>
        intro i r0 hs0
        rcases slot_after H i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; intro _ hntw; exact absurd R.state hntw
        · exact (hclk.row_ecn_hold_clock i r0 hs).clock_mono (by rw [hs'_clk]; omega)
      case row_fresh_isn =>
        intro i r0 hs0
        rcases slot_after H i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact FreshIsnClock.of_time_wait R.state
        · exact (hclk.row_fresh_isn i r0 hs).clock_mono (by rw [hs'_clk]; omega)
  -- `HostQueueInv`.
  obtain ⟨ost, host, host_len, host_get, host_nd, host_ab1, host_ab2⟩ := hq_inv.owed_match
  have howed' := owedState_snoc_connRst host t nm inc.pair x m tx more
  have hprs_l' := pendingReports_snoc_connRst l t nm inc.pair x m tx more
  have hq' : HostQueueInv mem laws s' (l ++ [ev]) := by
    obtain ⟨prs, hprs, hnodup_prs, hpend_iff, hprs_iff⟩ := hq_inv.pending_reports_match
    refine ⟨⟨_, howed', by simp [host_len, hs'_len], ?_, host_nd, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro k hk
      rw [hs'_cap, hs'_start]
      by_cases hlt : k < s.owed_len.val
      · obtain ⟨it, ent, h1, h2, h3⟩ := host_get k hlt
        refine ⟨it, ent, ?_, ?_, h3⟩
        · rw [hs'_old k hlt]; exact h1
        · rw [List.getElem?_append_left (by omega)]; exact h2
      · have hkeq : k = s.owed_len.val := by omega
        subst hkeq
        refine ⟨item, _, hs'_new, ?_, hitem⟩
        rw [List.getElem?_append_right (by omega), host_len, Nat.sub_self]; rfl
    · intro nm0 entry hmem
      obtain ⟨i, r0, ends0, seq0, tos0, hop0, p0, v0, e0, hsi, hrid, hrst, hom⟩ := host_ab1 nm0 entry hmem
      rcases slot_before H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
      · subst i; subst r0
        exact ⟨at_, _, ends0, seq0, tos0, hop0, p0, v0, e0, slot_at H, (recordId_eq H).trans hrid,
          R.reset.trans hrst, hom⟩
      · exact ⟨i, r0, ends0, seq0, tos0, hop0, p0, v0, e0, hsi', hrid, hrst, hom⟩
    · intro i r0 ends0 seq0 tos0 hop0 p0 v0 e0 hsi hrst
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [recordId_eq H]; exact host_ab2 at_ row ends0 seq0 tos0 hop0 p0 v0 e0 hslot (R.reset.symm.trans hrst)
      · exact host_ab2 i r0 ends0 seq0 tos0 hop0 p0 v0 e0 hsi0 hrst
    · rintro ⟨i, r0, hsi, hne0, hdef0⟩
      rw [hs'_dm]
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact absurd R.deferred0 hdef0
      · exact hq_inv.deferred_rows_sync ⟨i, r0, hsi0, hne0, hdef0⟩
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact absurd R.deferred0 hdef0
      · exact List.mem_append_left _ (hq_inv.deferred_row_logged i r0 hsi0 hne0 hdef0)
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact absurd R.deferred0 hdef0
      · exact hq_inv.deferred_tw_live i r0 hsi0 hne0 hdef0
    · intro _; rw [hs'_len]; omega
    · rw [hs'_dm]; exact hq_inv.deferred_mask_bits
    · intro hdm0; rw [hs'_da]; exact hq_inv.deferred_at_far (by rw [← hs'_dm]; exact hdm0)
    · intro hro i r0 hsi
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [R.reports]; exact hq_inv.reports_owed_sound (by rw [← hs'_rep]; exact hro) at_ row hslot
      · exact hq_inv.reports_owed_sound (by rw [← hs'_rep]; exact hro) i r0 hsi0
    · intro hao i r0 hsi
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        cases hadv : c.retrans.negative_advice_owed
        · rfl
        · have := hq_inv.advice_owed_sound (by rw [← hs'_adv]; exact hao) at_ row hslot
          rw [R.advice hadv] at this; cases this
      · exact hq_inv.advice_owed_sound (by rw [← hs'_adv]; exact hao) i r0 hsi0
    · refine ⟨prs, by rw [hprs_l']; exact hprs, hnodup_prs, fun i r0 hsi => ?_, fun nm0 rp => ?_⟩
      · rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
        · subst i; subst r0
          have hpr : rowPendingReports c = rowPendingReports row := by
            unfold rowPendingReports; rw [R.reports]
          rw [hpr, R.reports]; exact hpend_iff at_ row hslot
        · exact hpend_iff i r0 hsi0
      · rw [hprs_iff nm0 rp]
        constructor
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases slot_before H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
          · subst i; subst r0
            have hpr : rowPendingReports c = rowPendingReports row := by
              unfold rowPendingReports; rw [R.reports]
            exact ⟨at_, _, slot_at H, (recordId_eq H).trans hrid, by rw [hpr]; exact hrp⟩
          · exact ⟨i, r0, hsi', hrid, hrp⟩
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
          · subst i; subst r0
            have hpr : rowPendingReports c = rowPendingReports row := by
              unfold rowPendingReports; rw [R.reports]
            exact ⟨at_, row, hslot, (recordId_eq H).symm.trans hrid, by rw [← hpr]; exact hrp⟩
          · exact ⟨i, r0, hsi0, hrid, hrp⟩
  -- The row invariants.
  have hRows' := TcpLayerTopFrameHostRows.rowsInv_after H hR hRows hR' hclk'
    (changedRows_restore H hRows hst R.state R.cold R.reset R.reports R.settings R.send R.recv
      R.agreed R.ends R.send_cold R.congestion R.rtt R.idle R.isn R.send_buffer R.recv_buffer R.send_len
      R.recv_len R.early R.sacked R.r2 R.una_since R.probe_since R.outstanding_since R.challenge
      R.cc R.tx_base_sum R.tx_max_len R.rtt_config R.now_le R.heard R.keep_alive_from R.from_tw
      hmatch' hsyns (eNextRtt := R.next_rtt_config))
    (changedPairs_of_same H hRows R.ends (R.state.trans hst.symm))
  have hNB' := TcpLayerTopFrameHostDue.notBefore_after H hRows hNB
    (changedNotBefore_restore H hNB hst R.state R.retransmit R.persist R.ack R.idle_timer
      R.keep_alive_at R.user_timeout_at R.time_wait R.wake R.tw_at_far R.keep_alive_owed R.rtt_config
      (by rw [hproto2']; exact anchor))
  have hDue' := TcpLayerTopFrameHostDue.due_after H hRows hDue
    (changedDue_restore H hDue hst R.owes R.ack_owed0 R.ack0
      (TcpLayerTopFrameHostDue.noNewAck_snoc_unprocessed (x := x) (tx := tx) rfl
        (by rw [hproto2']; simp) hne)
      (by rw [hproto2']; exact hsnd2.trans hsnd1) (hmatch0.tw_una_max hst) R.send)
  -- `Allowed` and `Kept`.
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [ev]) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro e member ti prot equal
    rw [List.mem_singleton] at member
    subst e
    change CallsEv.connRstOwe _ _ _ _ _ _ _ = CallsEv.unmatchedIcmp ti prot at equal
    cases equal
  have hall_exact : r.Allowed (l ++ [ev]) := by
    obtain ⟨ost', host', -⟩ := hq'.owed_match
    obtain ⟨prs, hprs, -⟩ := hq'.pending_reports_match
    exact ⟨⟨cs', hR'⟩, ⟨ost', host'⟩, ⟨prs, hprs⟩, hnd', unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
  have hkept' : Kept r tcpReading (l ++ [ev]) (h ++ [.below b]) :=
    kept_snoc_connRst hrel.kept b t nm inc.pair x m tx more hb hall_exact
  -- `At` and `OnTime`.
  have hat' : r.At t [ev] := by
    intro e0 he0 te hte
    simp only [List.mem_singleton] at he0; subst he0
    simp only [r, tcpHostForm, HostCalls.form, CallsEv.time, ev, Option.some.injEq] at hte
    exact hte.symm
  have hsub_old : ∀ z ∈ l, z ∈ l ++ [ev] := fun _ hz => List.mem_append_left _ hz
  have hot' : OnTime r l [ev] t t := by
    intro hrec
    refine recoverable_of_tcpTopInv_step hrec hclk hR hRows hclk' hq' hR' hRows'
      hsub_old hle_l (by rw [hlat']) ?_ ?_ unmatched
    · intro i r0 inc0 hact_i
      rcases active_after H hRows i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨hne_i, hact0⟩
      · subst i; subst r0; subst inc0
        right
        have hproto_le : ∀ ev0 ∈ inc.proto, ev0.time ≤ t := by
          intro ev0 hev0
          have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem
            ev0 hev0
          rw [hclk.clock_eq] at h1'; exact Nat.le_trans h1' hle_l
        obtain ⟨hd0, hfr0⟩ := TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable hrec hR
          hmatch0.in_names hcs_nm hmatch0.not_ended (hRows.reopen_no_syn_data nm hmatch0.in_names)
          (hRows.listen_start_clean nm hmatch0.in_names) hproto_le
        have hp2 : inc2.proto = inc.proto ++ [Event.received x, Event.sent tx] := by rw [hproto2']; simp
        rw [recordId_eq H]
        show AckDeadlinesOkCalls (l ++ [ev]) nm inc2.agreed inc2.proto ∧ _
        rw [hp2]
        exact ackDeadlines_snoc_rst (tx := tx) hsub_old hne (le_of_eq hxt') (le_refl t) hd0 hfr0
      · left
        exact ⟨H.cs'_other _ (other_id_ne i r0 hne_i), hact0.2.2.2.in_names⟩
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (names_after H nm0).mp hnm0
      have hinc_l : inc0 ∈ cs nm0 := by
        by_cases heq : nm0 = nm
        · subst heq
          rw [H.cs'_nm, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨at_, c, slot_at H, clive, recordId_eq H, hmatch'⟩ hno
        · rw [H.cs'_other nm0 heq] at hinc0; exact hinc0
      have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, _, _, _, hm0⟩
        have hend_t := (hRows'.closed_inc_ended nm0 hnm0 inc0 hinc0 hno).1
        rw [hm0.not_ended] at hend_t; cases hend_t
      exact Or.inl ⟨hnm_l, hinc_l, hno_l⟩
  have noWireClose : NoWireClose (toHostLog [ev]) :=
    NoWireClose.call (by intro _ _ _ equal; simp [ev] at equal)
  have noWireClose_nrc : NoRttClearLog (toHostLog [ev]) :=
    NoRttClearLog.call (by intro _ _ _ equal; simp [ev] at equal)
  have noActiveOpen : NoActiveOpen (toHostLog [ev]) := by
    simp only [ev, toHostLog]
    exact (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)).append
      (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal))
  exact ⟨⟨hkept', hclk', hq', ⟨cs', hR', hRows', hNB', hDue'⟩,
    hrel.no_wire_close.appendCalls noWireClose, hrel.no_rtt_cleared.appendCalls noWireClose_nrc,
    hrel.open_first.appendCalls noActiveOpen⟩, hat', hot',
    cs', hR', hRows', hNB', hDue', H.cs'_nm, H.cs'_other⟩

end host

end TcpLayerTopCloseArriveTwNoRoom

namespace TcpLayerTopCloseArriveTwNoRoom

section top
open TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify

variable {M Bf Rn Rw Ow : Type}

theorem arrive_phase3_timeWait_noRoom_taken
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (htarg : TargetsRow mem s b i row hasFin)
    (htw : row.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (unicast : DestinationUnicast b)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (noRoom : ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
      canReopenTw row seg = true ∧ TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0)
    (room : s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed))
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l) :
    TimeWaitTakenRecords mem laws config key s cs l h now b := by
  let now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  have hnot_tw1 : isTimeWaitDue row now1 = false := hnot_tw
  have hnot_ut1 : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now1.val) := hnot_ut
  have hnow1_eq : now1.val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    unfold Machines.Rfc.clock; rw [← hrel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy, hign, hfind, hslot, hfin_eq⟩ := htarg
  obtain ⟨_, hmax_len, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨seg, hseg, -, -, hseg_fl, -, -, -, htxt0, -⟩ := seg_of_spec decoded bytes h4do
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  obtain ⟨fresh, zero⟩ := noRoom decoded seg ⟨proto, dg, src, dst, net, bytes, sy, hb_eq, haddr, hnet, hbytes, hdec, hseg, hsy, hign, hfind⟩
  obtain ⟨segSpec, hrec_net, -, hrep, -, -, -, -, -, htxt_s, hstmp_s, hfl_s, hseq_s, hack_s, hwin_s,
    hsrcp_s, hdstp_s⟩ := decode_received_ok_spec_facts hdec hseg
  have htext_le : seg.text.val ≤ 65535 := by omega
  have hign_seg : syn_ignored seg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hdis_f, hloc_f⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hwf0 := hRows.slot_wf i row hslot
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have maxWin := (hwf0.connected h4t).max_window_limit
  have hsh_snd := (hwf0.connected h4t).send_shift_le
  have hirs_lo := (hwf0.connected h4t).irs_min
  have hirs_nxt := (hwf0.connected h4t).irs_le_next
  have hnxt_edge := (hwf0.connected h4t).next_le_edge
  have hW_le := (hwf0.connected h4t).window_limit
  have hedge_lim := (hwf0.connected h4t).edge_lt_limit
  have fromTime := (hwf0.connected h4t).keep_alive_from
  have outTime := (hwf0.connected h4t).outstanding_since
  have heardTime := (hwf0.connected h4t).last_heard
  obtain ⟨inc, hinc_last, hrmi, _⟩ := (hwf0.connected h4t).matched
  have hact : ActiveRowInc mem laws s cs l i row inc :=
    ⟨hslot, (by rw [htw]; intro h0; cases h0), hinc_last, hrmi⟩
  obtain ⟨huna_max, -, -, hka_far, hidle_eq, hrecv_fin, -, hiss_lt_una, -⟩ :=
    timeWait_send_facts hR hRows hNb hact htw
  have hnss : row.state ≠ .SynSent := by rw [htw]; exact conn.State.noConfusion
  obtain ⟨rs, hrs, _, done, _⟩ := hrmi.rcv_sync h4t hnss
  have hdone : rs.finDone = true := done.trans hrecv_fin
  have hinc_mem := List.mem_of_getLast? hinc_last
  obtain ⟨recordNet, recordNetwork, _, het_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hpeer : (peerSyn inc.proto).isSome = true := by
    have trace := receiveState_isSome_iff_peerSyn_of_valid
      het_inc.events_ok
    change (receiveState inc.agreed inc.proto).isSome = (peerSyn inc.proto).isSome at trace
    rw [hrs] at trace
    exact trace.symm
  have hiss_lt : row.send.iss.val < row.send.max.val := by rw [← huna_max]; exact hiss_lt_una
  have hack := (hrmi.snd_sync h4t hiss_lt).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    simp [established, hpeer, hack, hiss_lt_una]
  have settled := (hrmi.agreed_sync h4t hnss).2.2.2.2.2 hest
  have hB : 4294967296 ≤ row.recv.next.val := by
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    omega
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [htw]; trivial)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy (dgCeBit dg) now
    hdec hfind hslot hfin_eq hp3
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  have hends_ok : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends :=
    ends_of_eq_row_ends hnet_m_sym hsp_eq.symm hdp_eq.symm
  have hrow_get : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrep_sound_i : row.reports.pending = true → s.reports_owed = true := fun hp => by
    cases hro : s.reports_owed
    · have := hQ.reports_owed_sound hro i row hslot; rw [hp] at this; cases this
    · rfl
  have hadv_sound_i : row.retrans.negative_advice_owed = true → s.advice_owed = true := fun hp => by
    cases hao : s.advice_owed
    · have := hQ.advice_owed_sound hao i row hslot; rw [hp] at this; cases this
    · rfl
  -- Connect addresses, ports, `network inc.pair`, `cs nmId = pre ++ [inc]`
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  obtain ⟨pre, hcs_eq⟩ : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    cases h0 : cs (slotRecordId i row) with
    | nil => rw [h0] at hinc_last; simp at hinc_last
    | cons a rest =>
      rw [h0] at hinc_last
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hinc_last
      obtain rfl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  obtain ⟨x, hxt, hxb, hxs, hxarr, silent, offered, challenge, quietRead, hrecv_ok⟩ :=
    TcpLayerTopCloseArriveReopen.zero_room_reopen_observation
      (now := now1) hR hact htw hrec_net hrep hseq_s hfl_s hstmp_s hdis_f hloc_f fresh zero
  have offer : x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened :=
    offered.trans (offerRead cs inc hact)
  have notProcess : x.d.action ≠ .process := by rw [silent]; decide
  have scope := (Bool.and_eq_true_iff.mp fresh).1
  have xNoAck : x.seg.header.flags.ack = false := by
    have flags := scope
    simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true, Bool.not_eq_true'] at flags
    obtain ⟨⟨⟨_, ack⟩, _⟩, _⟩ := flags.2
    rwa [hxs, hfl_s]
  have noCross : crossingSynAck inc.proto x = false := by
    apply crossingSynAck_false_of_tests
    have noSynAck : x.seg.isSynAck = false := by simp [Segment.isSynAck, xNoAck]
    unfold crossingSynAckTests
    split <;> simp [noSynAck]
  rw [hnet_pair] at recordNetwork
  obtain rfl := Option.some.inj recordNetwork
  have valid := het_inc.2.2.2.2.1
  have nonempty : inc.proto ≠ [] := by
    intro empty
    have same := hpeer
    rw [empty] at same
    cases same
  have prior := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid valid nonempty
  have hag_ok : AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.received x]) inc.agreed := by
    apply TcpLayerTopDataArriveRfcCore.agreedOk_snoc_nonProcess _ _ _ _ _ notProcess noCross
    exact prior
  have hq : x.d.queued = rs.queued :=
    quietRead.1.trans (receiveState_queued_empty_of_finDone valid.2.2.2.2.2.2.2.2.2.2 hrs hdone).symm
  have nativeTime : row.now.val ≤ now1.val := Nat.le_trans (hClk.row_now_le i row hslot) hclk_le
  have sp := hrmi.state_sync h4t
  rw [htw] at sp
  have state : timeWait inc.agreed inc.proto = true := sp.1
  have notLastAck : lastAck inc.agreed inc.proto = false := sp.2.2.1
  have phase' : phase inc.agreed inc.proto = .synchronized := by
    have read := hrmi.phase_eq
    unfold rowPhase at read
    rwa [htw] at read
  obtain ⟨issued, una, next, _, _, _⟩ := hrmi.snd_sync h4t hiss_lt
  have unaNext : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [una, next, huna_max]
  have issSome : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [issued]; rfl
  -- The ports of the record's log.
  have hports : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort) := by
    intro y hy
    obtain ⟨ev, hev, hmap⟩ := List.mem_filterMap.mp hy
    obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp hev
    have hends := TcpLayerTopCloseReopen.hostReads_entries_ends_match_pair hR hrmi.in_names inc hinc_mem en hen
    rw [hxs, hloc_port, hrem_port]
    cases en with
    | sent sx sm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := hends.1 sx sm rfl
      exact Prod.ext this.1 this.2.1
    | received rx rm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := hends.2 rx rm rfl
      exact Prod.ext this.1 this.2.1
    | wire w =>
      simp [Entry.event?] at hpr; subst hpr
      cases w with
      | sent sx => exfalso; exact het_inc.1 (.wire (.sent sx)) hen
      | received rx => exfalso; exact het_inc.1 (.wire (.received rx)) hen
      | _ => simp at hmap
    | user t c =>
      cases c <;> simp [Entry.event?] at hpr
      subst hpr; simp at hmap
    | _ => simp [Entry.event?] at hpr
  have htw_lt : x.t < twAnchor inc.agreed inc.proto + 2 * mslMs := by
    rw [hxt]
    obtain ⟨htw_ex, hfar_ex⟩ := hNb.time_wait_exact i row inc hact htw
    have hntw := hnot_tw1; unfold isTimeWaitDue at hntw; rw [htw] at hntw
    simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hntw
    have hnow_le : now1.val ≤ seq.FAR.val := by
      have hfar_v : seq.FAR.val = 18446744073709551615 := seq.FAR_val
      have hb := now1.hBounds; change now1.val < 2 ^ 64 at hb; omega
    by_cases hlt : twAnchor inc.agreed inc.proto + 2 * mslMs < seq.FAR.val
    · have h1 : row.timers.time_wait.val = twAnchor inc.agreed inc.proto + 2 * mslMs := by
        rw [htw_ex, Nat.min_eq_left (Nat.le_of_lt hlt)]
      rcases hntw.1 with hge | hgt
      · rw [h1] at hge; exact absurd hlt hge
      · rw [h1] at hgt; exact Nat.lt_of_not_ge hgt
    · by_cases heq : twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val
      · have htf : row.tw_at_far = true := by rw [hfar_ex, heq]; simp
        rcases hntw.2 with hne | hff
        · exact heq ▸ Nat.lt_of_le_of_ne hnow_le (fun e => hne (UScalar.eq_of_val_eq e))
        · rw [htf] at hff; cases hff
      · exact Nat.lt_of_le_of_lt hnow_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
  -- The arrival's checks.
  have hsy_sync : synced inc.agreed inc.proto = true := by unfold synced; rw [phase']
  have hrn : x.d.rcvNxt = rs.next := by
    have hrn0 := (hrecv_ok.2.2.2.2.2.2.2.2.2.2 hsy_sync).2.1
    unfold RcvNxtOk at hrn0; rw [hrs] at hrn0; exact hrn0
  have rxq : RxQuiet inc.agreed inc.proto x :=
    ⟨Or.inr (Or.inr silent), fun q hq' => by rw [hrs] at hq'; cases hq'; exact hq,
      fun q hq' => by rw [hrs] at hq'; cases hq'; exact hrn, noCross⟩
  have hostTimes : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ x.t := by
    intro e he ta hta
    rw [hxt]; exact Nat.le_trans (hClk.host_time_le e he ta hta) hclk_le
  have entryTimes : ∀ y ∈ entries inc.log, y.time ≤ x.t := fun y hy =>
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hostTimes hrmi.in_names inc hinc_mem y hy
  have protoTimes : ∀ ev ∈ inc.proto, ev.time ≤ x.t := fun ev hev =>
    Uniq.proto_event_time_le hR hostTimes hrmi.in_names hinc_mem hev
  have hCap' : ∀ cap, (tcpLocalConfigOf config.receive_bytes key).maxSndWndCap = some cap →
      (sndState inc.agreed (inc.proto ++ [.received x])).maxWnd ≤ cap := by
    intro cap hc; simp [tcpLocalConfigOf] at hc
  have hv1 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (netSwap (TcpSegmentRfc.netOf net)) 0 inc.agreed (inc.proto ++ [.received x]) :=
    TcpLayerTopCloseArriveTwRfc.validTraceUntimed_snoc_tw _ key _ 0 inc.agreed inc.proto x valid
      hports protoTimes hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort notLastAck htw_lt
      hCap' hag_ok hrecv_ok
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have localNet : m.localAddress = (netSwap (TcpSegmentRfc.netOf net)).localAddress := by
    rcases hfam with ⟨a, b', rfl, rfl, rfl⟩ | ⟨a, b', rfl, rfl, rfl⟩ <;> rfl
  have htr1 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (netSwap (TcpSegmentRfc.netOf net)) 0 tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m]) inc.start.isReopened :=
    TcpLayerTopCloseArriveTwRfc.endpoint_snoc_tw_core _ key _ 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened x m het_inc hrmi.no_pending_obl hports entryTimes
      hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort state phase' issSome unaNext htw_lt
      (Or.inr notProcess) hCap' hag_ok hrecv_ok hrmi.no_abort_call localNet
      (by rw [hxarr]; rfl) offer challenge
  have flags1 := TcpLayerTopHandshakeSynSentDropSpec.state_flags_snoc_np notProcess inc.agreed inc.proto
  have anchor1 : twAnchor inc.agreed (inc.proto ++ [.received x]) = twAnchor inc.agreed inc.proto := by
    rw [twAnchor_snoc_received_stay inc.agreed inc.proto x state (by rw [flags1.1]; exact state)]
    have noRestart : restartsTimeWait inc.agreed inc.proto x = false := by
      unfold restartsTimeWait; rw [silent]; simp
    rw [noRestart]; rfl
  have hnlaT : ¬ (lastAck inc.agreed (inc.proto ++ [.received x]) = true ∧
      ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true) := by
    rw [flags1.2.2.1, notLastAck]; simp
  have hntwT : ¬ (timeWait inc.agreed (inc.proto ++ [.received x]) = true ∧
      twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs ≤
        (tcpHostForm config.receive_bytes key).clock l now) := by
    rintro ⟨-, late⟩
    rw [anchor1, ← hnow1_clk, ← hxt] at late
    omega
  -- The native run: the tentative reopen, the restore, and the queued reset.
  have flagsOff : (TcpProtoSpec.Flags.ofNat seg.flags.val).ack = false ∧
      (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = false := by
    have flags := scope
    simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true, Bool.not_eq_true'] at flags
    obtain ⟨⟨⟨_, ack⟩, rst⟩, _⟩ := flags.2
    exact ⟨ack, rst⟩
  obtain ⟨ackFlag, rstFlag⟩ := flagsOff
  have bitAck : (TcpProtoSpec.Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) :=
    TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack seg.flags).symm.trans
      (TcpLayerHas.has_eq seg.flags arrive.ACK))
  have bitRst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) :=
    TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst seg.flags).symm.trans
      (TcpLayerHas.has_eq seg.flags arrive.RST))
  have noAckSeg : ((seg.flags &&& arrive.ACK) != 0#u8) = false := bitAck.symm.trans ackFlag
  have noRstSeg : ((seg.flags &&& arrive.RST) != 0#u8) = false := bitRst.symm.trans rstFlag
  have textBound : seg.text.val < 4294967296 := by omega
  obtain ⟨reply, resetRun, replyValue⟩ :=
    TcpLayerTopHandshakeSynSentZeroMss.reset_for_noAck_spec seg noAckSeg noRstSeg textBound
  obtain ⟨final, finalRows, _, _, finalSettings, -, freshPart, finalCount, finalAt, finalOther, run⟩ :=
    TcpLayerTopCloseArriveReopen.take_general_reopen_retained mem laws s rows' net bytes sy (dgCeBit dg)
      now1 hsame hdec hseg hign_seg hfind hrow_get htw nativeTime hnot_tw1 hnot_ut1 hka_far
      hidle_eq farRto hrep_sound_i hadv_sound_i hends_ok (.ResetAck reply)
      (.inr ⟨fresh, resetRun, zero, room⟩)
  obtain ⟨live, tentative, mask, pres, nfacts, finalEq, sound, deferred, limited⟩ := freshPart fresh
  subst finalEq
  -- The reset queued on the host.
  have lenLt : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
    have le := hClk.owed_len_le
    have ne : s.owed_len.val ≠ ((owedLaw laws).view s.owed).length := by
      intro same; apply room; apply UScalar.eq_of_val_eq; rw [Slice.len_val]; exact same
    omega
  let written : Tcp M Bf Rn Rw Ow :=
    { s with
      clock := now1
      rows := finalRows
      reports_owed := (restoredRow tentative live.incarnation mask).reports.pending || s.reports_owed }
  let present := seg.stamps.isSome
  let ecr := (seg.stamps.map (·.1)).getD 0#u32
  obtain ⟨after, oweRun, _, aKey, aTurn, -, -, aRep, aAdv, aDm, aDa, aStart, aCap, -, aPush⟩ :=
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec (s := written) laws hClk.owed_cap_pos hClk.owed_cap_ok
      hClk.owed_start_lt lenLt row.ends (.ResetAck reply)
      ((restoredRow tentative live.incarnation mask).settings.tos &&& 252#u8)
      (restoredRow tentative live.incarnation mask).settings.hop_limit present
      (TcpLayerTopCloseSpec.negotiatedResetTimestampValue (restoredRow tentative live.incarnation mask)) ecr
  have afterGen : after.generation = s.generation := (TcpLayerGeneration.owe_with_ts_generation oweRun :)
  obtain ⟨aLen, aOld, item, aNew, iEnds, iTos, iHop, iPres, iVal, iEcr, iSeq, iAck, iFlags⟩ :=
    aPush (by intro h0; cases h0)
  obtain ⟨after2, oweRun2, aFrame, -⟩ := TcpLayerTopDataTake.tcp_owe_with_ts_spec mem laws written row.ends
    (.ResetAck reply) ((restoredRow tentative live.incarnation mask).settings.tos &&& 252#u8)
    (restoredRow tentative live.incarnation mask).settings.hop_limit present
      (TcpLayerTopCloseSpec.negotiatedResetTimestampValue (restoredRow tentative live.incarnation mask)) ecr
    hClk.owed_cap_pos hClk.owed_cap_ok (Nat.le_of_lt lenLt) hClk.owed_start_lt
  rw [oweRun] at oweRun2
  obtain rfl := TcpLayerArrive.ok_inj oweRun2
  have take : Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes sy (dgCeBit dg) now1 =
      ok (.Row i, after) := by
    rw [run]
    show (Tcp.owe_with_ts mem written row.ends (.ResetAck reply)
        ((restoredRow tentative live.incarnation mask).settings.tos &&& 252#u8)
        (restoredRow tentative live.incarnation mask).settings.hop_limit present
      (TcpLayerTopCloseSpec.negotiatedResetTimestampValue (restoredRow tentative live.incarnation mask)) ecr >>=
          fun after => ok (Arrived.Row i, after)) = ok (Arrived.Row i, after)
    simp only [oweRun, bind_tc_ok]
  have harr : (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans take) (unicast _ _ _ _ _ hb_eq haddr hnet)
  -- The restored row against the row the arrival found.
  have kao0 : row.keep_alive_owed = conn.KeepAlive.No := hrmi.tw_probe_clear htw
  have idleIff := hwf0.idle_off_iff
  have R : RestoreRow row (restoredRow tentative live.incarnation mask) :=
    restoreRow_of pres nfacts sound deferred limited fresh idleIff nativeTime kao0
  obtain ⟨owed0, -, recv0, send0, early0, -⟩ := canReopen_facts fresh
  have fromTw0 : row.reopen.from_tw = false := by
    cases hf : row.reopen.from_tw
    · rfl
    · have := (hRows.reopen_saved_sync i row inc hact hf).1
      rw [htw] at this; cases this
  have same : ∀ p, p ∉ restoreParts → p.Same row (restoredRow tentative live.incarnation mask) :=
    restore_same pres nfacts fresh htw fromTw0 idleIff farRto nativeTime kao0
  have cnow : (restoredRow tentative live.incarnation mask).now = now1 := nfacts.now_eq
  -- The reset.
  have hxt' : x.t = (tcpHostForm config.receive_bytes key).clock l now := hxt.trans hnow1_clk
  let t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  let hold := TcpLayerTopHandshakeSynRecvRstObs.rstHeld inc.agreed (inc.proto ++ [.received x])
  let stamp := TcpLayerTopHandshakeSynRecvArmRstItem.rstStamp present ecr
  -- The reset's TSval: the restored row's timestamp clock with Timestamps in use, else 0.
  let tvR : UInt32 :=
    UInt32.ofNat (TcpLayerTopCloseSpec.negotiatedResetTimestampValue (restoredRow tentative live.incarnation mask)).val
  have hneg : TcpLayerTopCloseSpec.resetTimestampValue (restoredRow tentative live.incarnation mask) =
      TcpLayerTopCloseSpec.negotiatedResetTimestampValue (restoredRow tentative live.incarnation mask) := rfl
  let tx := TcpLayerTopHandshakeSynRecvRstRfc.rstTx (netSwap (TcpSegmentRfc.netOf net)) x.seg t stamp hold
    (tsval := tvR)
  let more := TcpLayerTopHandshakeSynRecvArmRstItem.rstMore inc x m
  obtain ⟨howed2, -, -, hpabort2, -⟩ := TcpLayerTopHandshakeSynRecvRstTrace.connRst_after_rstTx
    (netSwap (TcpSegmentRfc.netOf net)) inc.agreed inc.proto x t stamp hold _ rfl hrmi.no_owed_rst
    silent hrmi.not_ended (tsval := tvR)
  have marks : TcpLayerTopHandshakeSynRecvTake.StampMarks seg present ecr := by
    cases hs0 : seg.stamps with
    | none => exact Or.inl ⟨hs0, by simp [present, hs0], by simp [ecr, hs0]⟩
    | some pr => exact Or.inr ⟨pr.2, by simp [ecr, hs0], by simp [present, hs0]⟩
  have hstamp : x.seg.header.flags.ack = false → ∀ e, stamp = some e →
      e ∈ x.seg.tsValues.map (·.1) := fun _ e same => by
    rw [hxs]; exact TcpLayerTopHandshakeSynSentZeroMss.stamp_mem_tsValues hrep hstmp_s marks same
  have ingress : Lookup.discardsIngress x.arrival = false := by
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨ingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨i, row, hslot, h4t, hpair_eq⟩⟩
  have hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address :=
    ⟨by rw [hxs]; exact hloc_port, by rw [hxs]; exact hrem_port, hloc_a.symm⟩
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases hfam with ⟨a, b', rfl, rfl, rfl⟩ | ⟨a, b', rfl, rfl, rfl⟩ <;> rfl
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb_eq, hrem_a, hloc_a]
    refine (below_transport_exact h proto dg haddr hnet hbytes).trans ?_
    simp only [Rx.input, hxb, hxarr, m, dgArrival, source]
  have hostTimesT : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := fun e he ta hta => by
    have := hostTimes e he ta hta; rw [hxt'] at this; exact this
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro _; rw [unaNext]; simp
  have hph : phase inc.agreed inc.proto ≠ .start := by rw [phase']; decide
  have ip := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
    inc.pair.localSocket.address (entries inc.log ++ [.received x m])
  have htsv := TcpLayerTopHandshakeSynRecvArmRstItem.resetTsval_ok
    (c := restoredRow tentative live.incarnation mask) (t := t)
    hRows hslot hrmi h4t hnss hnet_pair hfits.1 hfits.2.1 (by rw [htw]; rfl)
    (by rw [← pres.agreed]; rfl) (by rw [← pres.send_cold]; rfl) (by rw [cnow]; exact hnow1_clk)
  rw [hneg] at htsv
  obtain ⟨-, -, hno0, -⟩ := connRst_hostReads_core
    (stamp := stamp) (hold := hold) (more := more) (tsval := tvR)
    hR hrmi.in_names hcs_eq hnet_pair hostTimesT hxt' hrmi.not_ended hnlaT hntwT hrmi.no_abort_call
    hrmi.no_pending_obl hph hflt hrmi.path_room
    (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen,
      netSwap, TcpSegmentRfc.netOf])
    hports hv1 htr1 silent hstamp (fun _ => htsv.1.imp id fun h0 => ⟨h0.1, h0.2 _⟩) (fun _ => htsv.2)
    hfits hdispatch
    (TcpLayerTopHandshakeSynRecvRstObs.rstHeld_ok _ _) rfl ip
  have hinc : TcpLayerTopHandshakeConnRstStep.rstInc inc x m tx more =
      TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m), .entry (.sent tx more)] := by
    simp [TcpLayerTopHandshakeConnRstStep.rstInc, TcpLayerTopRecoverable.extendLast,
      TcpLayerTopFrame.Inc.appendOwn, List.append_assoc]
  have hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m), .entry (.sent tx more)]).log)
      inc.start.isReopened := by
    rw [← hinc]; exact hno0
  -- The restored row against the log after the arrival and the reset.
  have htx : TxQuiet inc.agreed (inc.proto ++ [.received x]) tx :=
    ⟨TcpLayerTopHandshakeSynRecvRstObs.quietRst_rstTx _ x.seg t stamp hold (tsval := tvR),
      TcpLayerTopHandshakeSynRecvRstMatch.rstHeld_covers _ _,
      TcpLayerTopHandshakeSynRecvRstRx.awaitingRstClose_snoc_replyRst_rx _ _ silent, hpabort2⟩
  have hev : ∀ h0 ∈ toHostLog [(CallsEv.connRstOwe t (slotRecordId i row) inc.pair x m tx more :
      CallsEv Msg)], TcpLayerTopFrame.NonOpenOf (slotRecordId i row) h0 := by
    intro h0 hh0
    rw [TcpLayerTopHandshakeConnRstHost.toHostLog_connRst, List.mem_cons, List.mem_singleton] at hh0
    rcases hh0 with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  have hts' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs <
            (restoredRow tentative live.incarnation mask).now.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824 := by
    intro on tc htc
    obtain ⟨someState, -, -, -, -, -, read⟩ := hrmi.ts_sync h4t on
    cases old : tsState inc.agreed inc.proto with
    | none => have absent := someState hnss; rw [old] at absent; cases absent
    | some c0 =>
      obtain ⟨recent, lastAck, lastRecord, age, sentLe, edgeLe⟩ := read c0 old
      obtain ⟨after1, hafter1, r1, r2, r3, r4⟩ := timeWait_np_timestamp notProcess old
        hrecv_ok.2.2.2.2.1 (fun v => by have := age v; rw [lastRecord, hxt]; omega)
      rw [hafter1] at htc
      obtain rfl := Option.some.inj htc
      refine ⟨r1.trans recent, r2.trans lastAck, r3.trans lastRecord, fun v => ?_, sentLe, edgeLe⟩
      have := r4 v
      rw [r3, lastRecord, hxt] at this
      rw [cnow]; exact this
  have hece' : eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true := by
    rw [TcpLayerTopCloseArriveTwRfc.eceOn_snoc_received, quietRead.2.1]
    simp [silent]
    exact Bool.eq_iff_iff.mpr (hrmi.ecn_sync h4t).2.2.2.1
  have hbnd : TcpLayerTopFrame.RowBounds row := TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot h4t
  have hmatch1 := rowMatchesInc_noRoom (bufLaw laws) (runsLaw laws)
    (evs := [(CallsEv.connRstOwe t (slotRecordId i row) inc.pair x m tx more : CallsEv Msg)])
    (m := m) (more := more) htw hrmi hbnd rxq htx hev howed2 hno' hts' hece' same send0
    (by rw [R.send_buffer]) recv0 (by rw [R.recv_buffer]) early0 (by rw [R.early])
    (by rw [R.heard, cnow]; exact Nat.le_trans heardTime nativeTime)
    (by rw [R.keep_alive_from, cnow]; exact Nat.le_trans fromTime nativeTime)
    owed0 pres.probes_le
    ⟨pres.ecn_ece, pres.ecn_cwr, pres.ecn_red⟩ silent
  rw [← hinc] at hmatch1
  -- The queued item.
  have ackField : x.seg.header.seq + UInt32.ofNat x.seg.segLen = UInt32.ofNat item.ack.val := by
    rw [iAck, hxs]
    rw [replyValue]
    unfold Segment.segLen
    rw [hseq_s, ← htxt_s, hfl_s]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat']
    omega
  have itemMatches := TcpLayerTopHandshakeSynSentZeroMss.owedItem_rstTx_noAck_ts item x m t present ecr
    hold hrmi h4t hnet_pair xNoAck (iEnds) (by rw [iTos, R.settings]) (by rw [iHop, R.settings])
    iPres iVal iEcr iSeq ackField iFlags hfits.1 hfits.2.1
  -- The step.
  have anchor : twAnchor inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      twAnchor inc.agreed inc.proto :=
    (twAnchor_snoc_sent_tw tx (by rw [flags1.1]; exact state)).trans anchor1
  have repSame : ((restoredRow tentative live.incarnation mask).reports.pending || s.reports_owed) =
      s.reports_owed := by
    rw [R.reports]
    cases hp : row.reports.pending
    · rfl
    · simp [hrep_sound_i hp]
  obtain ⟨related, atTime, onTime, cs', hR', hRows', hNb', hDue', hcs'_nm, hcs'_other⟩ := noRoom_step_rel
    (s' := after) (x := x) (m := m) (stamp := stamp) (hold := hold) (more := more) (item := item)
    (tsval := tvR)
    hrel hR hRows hNb hDue hslot htw R hcs_eq hrmi hph hnet_pair silent hstamp
    (fun _ => htsv.1.imp id fun h0 => ⟨h0.1, h0.2 _⟩) (fun _ => htsv.2) noCross hxt'
    reading hfits hdispatch hports hv1 htr1 hnlaT hntwT
    (TcpLayerTopHandshakeSynRecvRstObs.rstHeld_ok _ _) rfl ip
    (by rw [aFrame]; exact hnow1_eq) aStart aCap aLen lenLt aOld aNew itemMatches aKey aTurn
    (aRep.trans repSame) aAdv aDm aDa (by rw [aFrame]; exact finalCount)
    (fun j ne => by rw [aFrame]; exact finalOther j ne)
    (by rw [aFrame]; exact Nat.le_of_eq (congrArg (·.val) cnow)) anchor (by rw [aFrame]; exact finalAt) hmatch1
  -- The records: the restored row reads the saved incarnation `live.incarnation`, which the
  -- tick kept equal to the row's (`TwPreserved`) but for the probes it may only lower.
  refine ⟨after, _, harr, related, ⟨cs', hR', hRows', hNb', hDue', fun records => ?_⟩, atTime, onTime⟩
  have reads : TcpLayerTopRowReads.RowReads row inc := ((records i row hslot).last inc hinc_last).2.1
  have hprobes0 : (restoredRow tentative live.incarnation mask).probes_unanswered = 0#u8 := by
    apply UScalar.eq_of_val_eq
    have bound := pres.probes_le
    change live.incarnation.probes_unanswered.val ≤ row.incarnation.probes_unanswered.val at bound
    have zero : row.incarnation.probes_unanswered = 0#u8 := reads.tw_probes_zero htw
    rw [zero] at bound
    exact Nat.eq_zero_of_le_zero bound
  have hhandoff : (restoredRow tentative live.incarnation mask).retrans.first_handoff =
      row.retrans.first_handoff := by
    change live.retrans.first_handoff = _; rw [pres.retrans]
  have hprobe_seen : (restoredRow tentative live.incarnation mask).retrans.probe_seen =
      row.retrans.probe_seen := by
    change live.retrans.probe_seen = _; rw [pres.retrans]
  have hprobe_ans : (restoredRow tentative live.incarnation mask).probe_answered = row.probe_answered := by
    change live.probe_answered = _; exact pres.probe_answered
  have hece : (restoredRow tentative live.incarnation mask).ecn.ece_owed = row.ecn.ece_owed := by
    change live.ecn.ece_owed = _; exact pres.ecn_ece
  have hlast_send : row.incarnation.last_send.val ≤
      (restoredRow tentative live.incarnation mask).incarnation.last_send.val := by
    change row.incarnation.last_send.val ≤ live.incarnation.last_send.val
    rw [pres.last_send]
  have hchal_win : (restoredRow tentative live.incarnation mask).challenge.window_ms =
      row.challenge.window_ms := by
    change live.challenge.window_ms = _; rw [pres.challenge]
  have hchal_cnt : (restoredRow tentative live.incarnation mask).challenge.count.val ≤
      row.challenge.count.val := by
    change (if live.incarnation.challenge.count > tentative.settings.challenge_limit
        then tentative.settings.challenge_limit else live.incarnation.challenge.count).val ≤ _
    have same : live.incarnation.challenge = row.incarnation.challenge := pres.challenge
    rw [same]
    split_ifs with hgt
    · exact Nat.le_of_lt hgt
    · exact Nat.le_refl _
  exact TcpLayerTopRowsInvPlusClose.recordsInv_tw_noRoom records
    (by rw [aFrame]; exact finalCount) (fun j ne => by rw [aFrame]; exact finalOther j ne)
    hslot (by rw [aFrame]; exact finalAt) hcs_eq hcs'_nm hcs'_other htw R hest hprobes0 hhandoff
    hprobe_seen hprobe_ans hece hlast_send hchal_win hchal_cnt huna_max hiss_lt una next notProcess noCross
    (TcpLayerTopHandshakeSynRecvRstRfc.rstTx_flags (netSwap (TcpSegmentRfc.netOf net)) x.seg t stamp hold
      (tsval := tvR)).2.1
    (TcpLayerTopHandshakeSynRecvRstRfc.rstTx_fields (netSwap (TcpSegmentRfc.netOf net)) x.seg t stamp hold
      (tsval := tvR)).2.2.2.2.2
    (TcpLayerTopHandshakeSynRecvRstRfc.rstTx_flags (netSwap (TcpSegmentRfc.netOf net)) x.seg t stamp hold
      (tsval := tvR)).1
    (by change live.karn = _; exact pres.karn)

end top
end TcpLayerTopCloseArriveTwNoRoom
