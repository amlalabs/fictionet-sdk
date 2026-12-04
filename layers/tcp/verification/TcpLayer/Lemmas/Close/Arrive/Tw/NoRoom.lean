import TcpLayer.Lemmas.Row.Iw.Frames
import TcpLayer.Lemmas.Close.Arrive.TimeWait
import TcpLayer.Lemmas.Row.Recovery.FastGate.Idle
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Match
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Resumed
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Close.Arrival.Route
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.ClockFrame
/-! # Phase 3 (close): a fresh SYN on a TIME-WAIT row with no send room

RFC 9293 §3.10.7.4 and RFC 6191 §2: a fresh SYN may reopen a TIME-WAIT
connection. When the MSS the SYN names leaves no room for data (after the
timestamp option), the Rust reopens tentatively and at once restores the
TIME-WAIT row (`arrive.Conn.restore_time_wait`) and queues the reset
`arrive.reset_for` on the host (`owe_with_ts`). The record's log gains the
arrival (`RxAction.replyRst`, `TcpLayerTopCloseArriveReopen.zero_room_reopen_observation`)
and the reset (`CallsEv.connRstOwe`).

`rowMatchesInc_noRoom`: the restored row matches the record's log after both,
through the frame (`TcpLayerTopFrame.rowMatchesInc_frame`): the arrival is of
class `RxQuiet`, the reset of class `TxQuiet`, and the restore changes only the
two empty byte buffers' starts, the receive run discard boundary, the heard and
keep-alive start times, the R1 advice, the ECN timer hold and the unanswered
probes (`restoreParts`).
-/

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

/-- The row parts the TIME-WAIT restore may change: the starts of the two empty
buffers, the heard and keep-alive start times, the R1 advice, and the ECN timer
hold and the unanswered probes the tick before the arrival may lower. -/
def restoreParts : List Part :=
  [.sendBuffer, .recvBuffer, .recvEarly, .lastHeard, .keepAliveFrom, .retransState,
    .ecnState, .probesUnanswered]

private theorem getElem?_snoc2_lt {α : Type} {l : List α} {a b : α} {k : Nat} (hk : k < l.length) :
    (l ++ [a] ++ [b])[k]? = l[k]? := by
  rw [List.append_assoc, List.getElem?_append_left hk]

private theorem take_snoc2_of_le {α : Type} {l : List α} {a b : α} {k : Nat} (hk : k ≤ l.length) :
    (l ++ [a] ++ [b]).take k = l.take k := by
  rw [List.append_assoc, List.take_append_of_le_length hk]

private theorem lt_of_snoc2 {α : Type} {l : List α} {a b y : α} {k : Nat}
    (hk : (l ++ [a] ++ [b])[k]? = some y) (ha : a ≠ y) (hb : b ≠ y) : k < l.length := by
  have hlt : k < (l ++ [a] ++ [b]).length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [List.length_append, List.length_singleton] at hlt
  rcases Nat.lt_or_ge k l.length with h | h
  · exact h
  · exfalso
    rcases Nat.lt_or_ge k (l.length + 1) with h1 | h1
    · have hk' : k = l.length := by omega
      subst hk'
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hk
      simp at hk
      exact ha hk
    · have hk' : k = l.length + 1 := by omega
      subst hk'
      rw [List.getElem?_append_right (by simp)] at hk
      simp at hk
      exact hb hk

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

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The restored TIME-WAIT row `c` against the record's log after the zero-room
SYN `x` (`replyRst`) and its reset `tx`. -/
theorem rowMatchesInc_noRoom
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l evs : List (CallsEv Msg)} {nm : Nat} {row c : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (hst : row.state = .TimeWait)
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hb : TcpLayerTopFrame.RowBounds row)
    (hrx : RxQuiet inc.agreed inc.proto x)
    (htx : TxQuiet inc.agreed (inc.proto ++ [.received x]) tx)
    (hev : ∀ h0 ∈ toHostLog evs, TcpLayerTopFrame.NonOpenOf nm h0)
    (howed : owedReplies inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      owedReplies inc.agreed inc.proto)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m), .entry (.sent tx more)]).log)
      inc.start.isReopened)
    (hts' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < c.now.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824)
    (hece' : eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true)
    (hsame : ∀ p, p ∉ restoreParts → p.Same row c)
    (hsb : row.send_buffer.len = 0#usize) (hsbc : c.send_buffer.len = 0#usize)
    (hrb : row.recv_buffer.len = 0#usize) (hrbc : c.recv_buffer.len = 0#usize)
    (hearly : row.early.len = 0#usize) (hearlyc : c.early.len = 0#usize)
    (hlh : row.last_heard.val ≤ c.last_heard.val)
    (hkf : row.keep_alive_from.val ≤ c.keep_alive_from.val)
    (hack0 : row.ack_owed = false)
    (hprobes : c.probes_unanswered.val ≤ row.probes_unanswered.val)
    (hecs : c.ecn.ece_owed = row.ecn.ece_owed ∧ c.ecn.cwr_owed = row.ecn.cwr_owed ∧
      c.ecn.reduced_until = row.ecn.reduced_until) :
    RowMatchesInc lwB lwE (l ++ evs) nm c
      (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m), .entry (.sent tx more)]) := by
  have hqr := htx.quiet
  have hne : x.d.action ≠ .process := hrx.ne_process
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hne_ss : row.state ≠ .SynSent := by rw [hst]; intro h; cases h
  have same (p : Part) (hp : p ∉ restoreParts := by decide) : p.Same row c := hsame p hp
  have cst : c.state = .TimeWait := (same .state).trans hst
  have e_una : c.send.una = row.send.una := same .sendUna
  have e_max : c.send.max = row.send.max := same .sendMax
  have e_iss : c.send.iss = row.send.iss := same .sendIss
  have e_fin : c.send.fin = row.send.fin := same .sendFin
  have e_agreed : c.agreed = row.agreed := same .agreed
  have e_ends : c.ends = row.ends := same .ends
  have e_cong : c.congestion = row.congestion := same .congestion
  have e_rxw1 : c.has_rx_ack_window = row.has_rx_ack_window := (same .rxAckWindow).1
  have e_rxw2 : c.last_rx_ack_window = row.last_rx_ack_window := (same .rxAckWindow).2
  have cft : HasFourTuple c.state := by rw [cst]; trivial
  have hp2 : (TcpLayerTopFrame.Inc.appendOwn inc
      [.entry (.received x m), .entry (.sent tx more)]).proto =
      (inc.proto ++ [.received x]) ++ [.sent tx] := by
    rw [TcpLayerTopFrame.appendOwn_proto, List.append_assoc]; rfl
  have hent2 : entries (TcpLayerTopFrame.Inc.appendOwn inc
      [.entry (.received x m), .entry (.sent tx more)]).log =
      (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [TcpLayerTopFrame.appendOwn_entries, List.append_assoc]; rfl
  have hk := TcpLayerTopFrame.rxTx_kept (nm := nm) (l := l) (mx := m) (mt := more) hrx htx hev
  let keptL : List Obs := .owed :: .obl :: Obs.names :: Obs.awaits :: TcpLayerTopFrame.rxKept
  have hlog : ∀ o ∈ keptL, o.Kept nm l inc (l ++ evs) [.entry (.received x m), .entry (.sent tx more)] := by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · simp only [Obs.Kept, TcpLayerTopFrame.keptOf]
      rw [hp2]; exact howed
    rcases List.mem_cons.mp ho with rfl | ho
    · simp only [Obs.Kept, TcpLayerTopFrame.keptOf]
      exact fun _ => hno'
    exact hk o ho
  have lf (f : Fld) (hf : ∀ o ∈ f.logReads, o ∈ keptL := by decide) :=
    Fld.log_frame f hm (fun _ => hb) (fun o ho => hlog o (hf o ho)) (TcpLayerTopFrame.rowMatchesInc_field hm f)
  have htext : textStart c = textStart row := by
    unfold textStart; rw [same .sendUna, same .sendIss]
  have hcong := TcpLayerTopDataArriveRfcCore.cong_observers_snoc_nonProcess inc.agreed (entries inc.log) x m hne
  have hcongq := TcpLayerTopHandshakeSynRecvRstObsEnd.cong_observers_snoc_quiet (a := inc.agreed)
    (tr := entries inc.log ++ [Entry.received x m]) (x := tx) (m := more) (hq := hqr)
  have hecn := TcpLayerTopDataArriveRfcCore.ecn_observers_snoc_nonProcess inc.agreed inc.proto x hne hrx.noCross
  have hecnq := TcpLayerTopHandshakeSynRecvRstObs.ecn_observers_snoc_quiet (a := inc.agreed)
    (p := inc.proto ++ [Event.received x]) (x := tx) (hq := hqr)
  have hunamax : row.send.una = row.send.max := hm.tw_una_max hst
  have hboard : TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len =
      TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len := by
    simp [TcpLayerSackInv.boardOf, hearly, hearlyc]
  have hfin : keptPeerFin c = keptPeerFin row := by
    unfold keptPeerFin
    rw [same .recvFin, same .recvColdFin, same .recvNext, same .recvEdge]
  refine TcpLayerTopFrame.rowMatchesInc_frame hm (fun _ => hb) restoreParts hsame keptL hlog ?_
  frame_rest
  case listen_sync =>
    intro h; rw [cst] at h; cases h
  case syn_sent_syns =>
    intro h; rw [cst] at h; cases h
  case syn_recv_listen_carried =>
    intro h; rw [cst] at h; cases h
  case syn_unacked_no_text =>
    intro _ _ h; rw [cst] at h; cases h
  case retrans_sync =>
    intro _ hlt
    rw [same .sendUna, same .sendMax, hunamax] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  case sent_before =>
    intro _ y h1 h2
    rw [htext] at h1
    rw [htext, hsbc] at h2
    have h3 := Nat.lt_of_lt_of_le h2 (Nat.min_le_left _ _)
    change y < textStart row + 0 at h3
    omega
  case written_eq =>
    intro _
    have h0 := lf .written_eq (by decide) hft
    rw [htext, hsbc, same .sendMax]
    rw [hsb] at h0
    exact h0
  case send_buf_bytes =>
    intro _
    have h0 := lf .send_buf_bytes (by decide) hft
    try dsimp only [Fld.holds] at h0 ⊢
    obtain ⟨hlen, -⟩ := h0
    rw [hsb] at hlen
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hsbc, htext, same .sendFin, same .sendUna, same .sendIss]; exact hlen
    · rw [hsbc] at hk; exact absurd hk (Nat.not_lt_zero _)
  case recv_buf_bytes =>
    intro _ _
    have h0 := lf .recv_buf_bytes (by decide) hft hne_ss
    try dsimp only [Fld.holds] at h0 ⊢
    obtain ⟨e1, e2, e3, -⟩ := h0
    rw [hrb] at e1
    refine ⟨?_, ?_, ?_, fun k hk => ?_⟩
    · rw [hrbc]; exact e1
    · rw [same .recvNext, same .recvFin, same .recvIrs]; exact e2
    · rw [(same .recvColdUrgent).1, (same .recvColdUrgent).2, same .recvFin, same .recvIrs]; exact e3
    · rw [hrbc] at hk; exact absurd hk (Nat.not_lt_zero _)
  case rcv_sync =>
    dsimp only [Fld.holds]
    rw [same .state, same .recvNext, same .recvFin, same .recvEdge, hboard, hfin]
    exact lf .rcv_sync (by decide)
  case recv_early_bytes =>
    intro _ _ r hr
    rw [hearlyc] at hr
    simp [TcpLayerSackInv.boardOf] at hr
  case early_above_next =>
    intro _ r hr
    rw [hearlyc] at hr
    simp [TcpLayerSackInv.boardOf] at hr
  case early_last_newest =>
    exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by rw [hearlyc]; rfl)
  case kept_fin_backed =>
    dsimp only [Fld.holds]
    rw [same .state, hboard, hfin, same .recvColdFin]
    exact lf .kept_fin_backed (by decide)
  case alive_sync =>
    intro _
    have h0 := lf .alive_sync (by decide) hft
    obtain ⟨a1, a2, -⟩ := h0
    refine ⟨Nat.le_trans hprobes a1, fun hon => ?_, fun h => absurd cst h, fun h => absurd cst h⟩
    rw [same .idle] at hon
    obtain ⟨b1, b2, b3⟩ := a2 hon
    exact ⟨fun r hr => Nat.le_trans (b1 r hr) hlh, fun r hr => Nat.le_trans (b2 r hr) hkf,
      fun t0 ht0 => Nat.le_trans (b3 t0 ht0) hkf⟩
  case ack_allowance_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ _
    have halw : ackAllowance inc.agreed (inc.proto ++ [.received x]) =
        if (ackAllowance inc.agreed inc.proto).2 then (1, false)
        else ((ackAllowance inc.agreed inc.proto).1 + 1, false) := by
      unfold ackAllowance
      rw [TcpLayerTopCloseArriveOpenFinRfc.withPrefix_snoc_of, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    rw [hp2, TcpLayerTopHandshakeSynRecvRstObs.ackAllowance_snoc_quiet (hq := hqr), halw,
      same .recvUnack, same .ackOwed, hack0]
    have hle0 := (hm.ack_allowance_sync hft hne_ss).1
    split_ifs with hb'
    · have hz := (hm.ack_allowance_sync hft hne_ss).2.1 hb'
      rw [hz]; exact ⟨by decide, (fun h => by cases h), fun h => by cases h⟩
    · exact ⟨by omega, (fun h => by cases h), fun h => by cases h⟩
  case ack_owed_read =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ _ _ h0
    rw [hp2, TcpLayerTopHandshakeSynRecvRstObs.ackAllowance_snoc_quiet (hq := hqr)] at h0
    have := ackAllowance_snoc_received_pos inc.agreed inc.proto x
    omega
  case ts_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ hs
    rw [same .agreed] at hs
    obtain ⟨p1, p2, p3, p4, p5, p6, _⟩ := hm.ts_sync hft hs
    rw [hp2]
    simp only [TcpLayerTopHandshakeSynRecvRstObs.bytesSent_snoc_quiet (hq := hqr),
      TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
    obtain ⟨st1, st2⟩ := same .sendColdTs
    rw [st1, st2]
    refine ⟨fun hne' => ?_, p2, Nat.le_trans p3 (same .now), p4, p5, p6, fun tc htc => ?_⟩
    · rw [TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet (hq := hqr), Option.isSome_map]
      exact TcpLayerTopDataArriveRfcCore.tsState_isSome_snoc_nonProcess _ _ _ hne
        (p1 (by rw [← same .state]; exact hne'))
    · rw [TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet (hq := hqr)] at htc
      obtain ⟨tc1, htc1, rfl⟩ := Option.map_eq_some_iff.mp htc
      rw [same .tsRecent, same .lastAckSent, same .recvColdTs, same .recvNext, same .recvEdge]
      exact hts' hs tc1 htc1
  case ecn_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _
    obtain ⟨he1, he2, he3, -, he5, he6, he7, -, he10⟩ := hm.ecn_sync hft
    obtain ⟨se1, se2, se3⟩ := hecs
    rw [hp2, hent2, hecnq.1, hecnq.2.1, hecnq.2.2.1, hecnq.2.2.2.1, hecnq.2.2.2.2,
      hecn.1, hecn.2.1, hecn.2.2.1, hecn.2.2.2, hcongq.2.2.2.2.2, hcong.2.2.2.2.2,
      e_agreed, se1, se2, se3, e_una, TcpLayerTier1.eceDataEnd_congr e_fin e_max,
      TcpLayerTier1.ecnReductionCeiling_congr e_iss e_max,
      TcpLayerTopTimersSendRfc.peerSyn_snoc_sent,
      TcpLayerTopDataArriveRfcCore.peerSyn_snoc_nonProcess _ _ hne]
    exact ⟨he1, he2, he3, hece', he5, he6, he7, fun h => absurd cst h,
      TcpLayerTopInv.reductionWindow_keep he10
        ((TcpLayerTopHandshakeSynRecvRstObsEnd.lastReductionOffset_snoc_sent _ _ _ _).trans
          (TcpLayerTopCloseArriveTwRfc.lastReductionOffset_snoc_received _ _ _ _))
        ((TcpLayerTopHandshakeSynRecvRstObsEnd.stream_calls_snoc_quiet inc.agreed _ tx more hqr).2.2.1.trans
          (TcpLayerTopCloseArriveTwRfc.sentNew_snoc_received _ _ _ _))
        ((TcpLayerTopHandshakeSynRecvRstObs.ackedStreamOffset_snoc_quiet _ _ tx hqr).trans
          (TcpLayerTopDataArriveRfcCore.ackedStreamOffset_snoc_nonProcess _ _ _ hne))
        rfl rfl rfl rfl (fun g => Or.imp_right (fun h => by rw [cst] at h; cases h) g)
        (by rw [e_iss])⟩
  case cong_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ hest
    rw [hp2, TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet (hq := hqr),
      TcpLayerTopDataArriveRfcCore.established_snoc_nonProcess _ _ _ hne] at hest
    have previous := hm.cong_sync hft hest
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory rowRepairHistory at previous ⊢
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, _⟩ := previous
    have hrx2 : rxs ((inc.proto ++ [.received x]) ++ [.sent tx]) = rxs inc.proto ++ [x] := by
      simp [rxs, List.filterMap_append, Event.rx?]
    have hfx : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [] := by
      simp [hne]
    obtain ⟨sl1, sl2, sl3, sl4, sl5, sl6, sl7⟩ := same .sendColdLoss
    simp only [appendOwn_agreed, hent2, hp2, hcongq.1, hcongq.2.1, hcongq.2.2.1, hcongq.2.2.2.1,
      hcongq.2.2.2.2.1, hcong.1, hcong.2.1, hcong.2.2.1, hcong.2.2.2.1,
      TcpLayerTopDataArriveRfcCore.rtoRecoveryPoint_snoc_nonProcess _ _ _ _ hne,
      hrx2, List.filter_append, hfx, List.append_nil,
      e_cong, e_agreed, e_ends, e_una, e_max, e_rxw1, e_rxw2, sl1, sl2, sl3, sl4, sl5, sl6, sl7]
    refine ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, hc9, hc10, hc11, hc12, ?_, ?_⟩
    · intro ep hep
      obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := hc8 ep hep
      have hq : ∀ k, (entries inc.log).length ≤ k →
          episodeDataSend inc.agreed
            (entries inc.log ++ ([Entry.received x m] ++ [Entry.sent tx more])) k = false := by
        intro k hk
        have hcase : k - (entries inc.log).length = 0 ∨ k - (entries inc.log).length = 1 ∨
            2 ≤ k - (entries inc.log).length := by omega
        unfold episodeDataSend
        rw [List.getElem?_append_right hk]
        rcases hcase with h | h | h
        · rw [h]; simp
        · rw [h]; simp [streamSend, hqr.rst]
        · have hlen : ([Entry.received x m] ++ [Entry.sent tx more] : List (Entry Msg)).length ≤
              k - (entries inc.log).length := by simp; omega
          rw [List.getElem?_eq_none hlen]
      refine ⟨e1, e2, e3, e4, e5, fun hpos => ⟨(e6 hpos).1, ?_⟩,
        fun _ _ _ _ _ _ _ _ ⟨y, low, high, _⟩ _ => ?_⟩
      · rw [List.append_assoc]; exact (e6 hpos).2.append_quiet hq
      rw [hunamax] at low
      exact (Nat.not_lt.mpr low high).elim
    · intro _ _ _ _ _ _ y low high _
      rw [hunamax] at low
      exact (Nat.not_lt.mpr low high).elim
    · intro _ _ _ _ _ _ _
      refine ⟨fun impossible => (impossible cst).elim, ?_⟩
      intro _ _ _ _ _ _ _ y low high _
      rw [hunamax] at low
      exact (Nat.not_lt.mpr low high).elim
  case cubic_sync =>
    exact fun _ notTimeWait => (notTimeWait cst).elim

/-- What an eligible TIME-WAIT row has (`timeWaitSynScope`): no ACK owed or
timed, and all four buffers empty. -/
theorem canReopen_facts {B E : Type} {row : conn.Conn B E} {seg : arrive.Seg}
    (can : canReopenTw row seg = true) :
    row.ack_owed = false ∧ row.timers.ack = seq.FAR ∧ row.recv_buffer.len = 0#usize ∧
      row.send_buffer.len = 0#usize ∧ row.early.len = 0#usize ∧ row.sacked.len = 0#usize := by
  have scope := (Bool.and_eq_true_iff.mp can).1
  simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at scope
  obtain ⟨⟨⟨⟨⟨⟨⟨_, ⟨owed, timer⟩⟩, recv⟩, send⟩, early⟩, sacked⟩, _⟩, _⟩ := scope
  exact ⟨owed, timer, recv, send, early, sacked⟩

private theorem and_eq_far_iff (a b : U64) :
    (a &&& b) = seq.FAR ↔ a = seq.FAR ∧ b = seq.FAR := by
  have hfar : seq.FAR.bv = BitVec.allOnes 64 := by
    simp [seq.FAR, core.num.U64.MAX]; decide
  constructor
  · intro h
    have hbv : (a.bv &&& b.bv) = seq.FAR.bv := congrArg UScalar.bv h
    rw [hfar] at hbv
    have ha : a.bv = BitVec.allOnes 64 := by
      ext i
      have hi := congrArg (fun x => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hi
      rw [BitVec.getElem_allOnes]; exact hi.1
    have hb : b.bv = BitVec.allOnes 64 := by
      ext i
      have hi := congrArg (fun x => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hi
      rw [BitVec.getElem_allOnes]; exact hi.2
    exact ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat (ha.trans hfar.symm)),
      UScalar.eq_of_val_eq (congrArg BitVec.toNat (hb.trans hfar.symm))⟩
  · rintro ⟨rfl, rfl⟩
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    show seq.FAR.bv &&& seq.FAR.bv = seq.FAR.bv
    simp

/-- The restored row keeps every part of the row before the tick but `restoreParts`. -/
theorem restore_same {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lw : PoolProofs.Lawful bR bM} {row live tentative : conn.Conn B E} {now1 : U64} {mask : U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts lw live tentative decoded seg live.ends now1)
    (can : canReopenTw row seg = true) (state : row.state = .TimeWait)
    (fromTw : row.reopen.from_tw = false)
    (idle : row.idle = conn.Idle.Off ↔ (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR))
    (rto : row.timers.retransmit = seq.FAR) (now : row.now.val ≤ now1.val)
    (kao0 : row.keep_alive_owed = conn.KeepAlive.No) :
    ∀ p, p ∉ restoreParts → p.Same row (restoredRow tentative live.incarnation mask) := by
  obtain ⟨owed0, ack0, -, -, -, -⟩ := canReopen_facts can
  have settings : tentative.settings = row.settings := facts.settings.trans pres.settings
  have ackOwed : live.ack_owed = false := by
    have h := pres.ack_inactive.mpr ⟨owed0, ack0⟩
    exact h.1
  let c := restoredRow tentative live.incarnation mask
  have eSend : c.send = row.send := pres.send
  have eRecv : c.recv = row.recv := pres.recv
  have eRecvCold : c.recv_cold = row.recv_cold := pres.recv_cold
  have eSendCold : c.send_cold = row.send_cold := pres.send_cold
  have eSettings : c.settings = row.settings := settings
  intro p hp
  cases p
  case sendBuffer | recvBuffer | recvEarly | lastHeard | keepAliveFrom | retransState | ecnState | probesUnanswered =>
    exact absurd (by simp [restoreParts]) hp
  case state => show conn.State.TimeWait = row.state; exact state.symm
  case probeAt =>
    show live.incarnation.retrans.probe_at = row.incarnation.retrans.probe_at
    exact congrArg conn.RetransLimits.probe_at pres.retrans
  case resend => exact pres.resend
  case ends => exact pres.ends
  case bound => exact facts.bound.trans pres.bound
  case now => show row.now.val ≤ tentative.now.val; rw [facts.now_eq]; exact now
  case opened => exact pres.opened
  case reopenFromTw => show false = row.reopen.from_tw; exact fromTw.symm
  case agreed => exact pres.agreed
  case offerTs =>
    show TcpLayerUser.connSynTimestampOffer c = TcpLayerUser.connSynTimestampOffer row
    unfold TcpLayerUser.connSynTimestampOffer
    rw [eSendCold, show c.offer_timestamps = row.offer_timestamps from
      congrArg conn.Settings.offer_timestamps eSettings]
  case ecnEnabled => exact pres.ecn_enabled
  case sendIss => show c.send.iss = row.send.iss; rw [eSend]
  case sendUna => show c.send.una = row.send.una; rw [eSend]
  case sendNext => show c.send.next = row.send.next; rw [eSend]
  case sendMax => show c.send.max = row.send.max; rw [eSend]
  case sendWindow => show c.send.window = row.send.window; rw [eSend]
  case sendWl => exact ⟨by rw [eSend], by rw [eSend]⟩
  case sendMaxWindow => show c.send.max_window = row.send.max_window; rw [eSend]
  case sendFin => show c.send.fin = row.send.fin; rw [eSend]
  case recvNext => show c.recv.next = row.recv.next; rw [eRecv]
  case recvEdge => show c.recv.edge = row.recv.edge; rw [eRecv]
  case recvIrs => show c.recv.irs = row.recv.irs; rw [eRecv]
  case recvFin => show c.recv.fin = row.recv.fin; rw [eRecv]
  case recvUrgent => show c.recv.urgent = row.recv.urgent; rw [eRecv]
  case recvUnack => show c.recv.unacknowledged = row.recv.unacknowledged; rw [eRecv]
  case recvColdUrgent => exact ⟨by rw [eRecvCold], by rw [eRecvCold]⟩
  case recvColdTs => show c.recv_cold.ts_recent_at = row.recv_cold.ts_recent_at; rw [eRecvCold]
  case recvColdFin => show c.recv_cold.early_fin = row.recv_cold.early_fin; rw [eRecvCold]
  case recvColdLast => show c.recv_cold.early_last = row.recv_cold.early_last; rw [eRecvCold]
  case sendColdTs => exact ⟨by rw [eSendCold], by rw [eSendCold]⟩
  case sendColdLoss =>
    exact ⟨by rw [eSendCold], by rw [eSendCold], by rw [eSendCold], by rw [eSendCold],
      by rw [eSendCold], by rw [eSendCold], by rw [eSendCold]⟩
  case sendColdUrgent => exact ⟨by rw [eSendCold], by rw [eSendCold]⟩
  case crossing => show c.send_cold.crossing = row.send_cold.crossing; rw [eSendCold]
  case rxAckWindow => exact ⟨pres.has_rx_ack_window, pres.last_rx_ack_window⟩
  case tsRecent => exact pres.ts_recent
  case lastAckSent => exact pres.last_ack_sent
  case ackOwed => exact ackOwed.trans owed0.symm
  case nagle => exact congrArg conn.Settings.nagle eSettings
  case ccAlgorithm => exact congrArg conn.Settings.algorithm eSettings
  case retransLimits => exact congrArg conn.Settings.r2_ms eSettings
  case userTimeoutMs => exact congrArg conn.Settings.user_timeout_ms eSettings
  case keepAliveMs => exact congrArg conn.Settings.keep_alive_ms eSettings
  case reportsEnabled => exact congrArg conn.Settings.reports eSettings
  case tos => exact congrArg conn.Settings.tos eSettings
  case hopLimit => exact congrArg conn.Settings.hop_limit eSettings
  case congestion => exact pres.congestion
  case cubic => exact congrArg conn.Cc.cubic pres.cc
  case repair => exact congrArg congestion.Congestion.repair pres.congestion
  case timersAck =>
    show conn.Timers.NONE.ack = row.timers.ack
    rw [ack0]; unfold conn.Timers.NONE; rfl
  case timersRetransmit =>
    show conn.Timers.NONE.retransmit = row.timers.retransmit
    rw [rto]; unfold conn.Timers.NONE; rfl
  case idle =>
    show (if (tentative.settings.keep_alive_ms &&& tentative.settings.user_timeout_ms) = seq.FAR
      then conn.Idle.Off else conn.Idle.On) = row.idle
    rw [settings]
    by_cases far : (row.settings.keep_alive_ms &&& row.settings.user_timeout_ms) = seq.FAR
    · simp only [far, ↓reduceIte]; exact (idle.mpr ((and_eq_far_iff _ _).mp far)).symm
    · simp only [far, ↓reduceIte]
      cases hI : row.idle
      · exact absurd ((and_eq_far_iff _ _).mpr (idle.mp hI)) far
      · rfl
  case keepAliveOwed => exact (pres.probe_clear kao0).trans kao0.symm
  case probeAnswered => exact pres.probe_answered
  case outstandingSince => exact pres.outstanding_since
  case rtt => exact pres.rtt
  case karn => exact pres.karn
  case settingsRead =>
    exact ⟨congrArg conn.Settings.offer_timestamps eSettings,
      congrArg conn.Settings.challenge_limit eSettings,
      congrArg conn.Settings.challenge_interval_ms eSettings⟩

end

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


/-- The restored TIME-WAIT row `c` against the row `row` the arrival found, as the
changed-slot clauses read it. -/
structure RestoreRow {Bf Rn : Type} (row c : conn.Conn Bf Rn) : Prop where
  state : c.state = .TimeWait
  generation : c.generation = row.generation
  bound : c.bound = row.bound
  cold : ColdMaskSound c
  reset : c.reset = row.reset
  reports : c.reports = row.reports
  settings : c.settings = row.settings
  send : c.send = row.send
  recv : c.recv = row.recv
  agreed : c.agreed = row.agreed
  ends : c.ends = row.ends
  send_cold : c.send_cold = row.send_cold
  congestion : c.congestion = row.congestion
  reduced_until : c.ecn.reduced_until = row.ecn.reduced_until
  rtt : c.rtt = row.rtt
  idle : c.idle = row.idle
  send_buffer : c.send_buffer = { row.send_buffer with start := 0#usize, len := 0#usize }
  recv_buffer : c.recv_buffer = { row.recv_buffer with start := 0#usize, len := 0#usize }
  send_len : row.send_buffer.len = 0#usize
  recv_len : row.recv_buffer.len = 0#usize
  early : c.early = { row.early with len := 0#usize, dropped := 0#u64 }
  sacked : c.sacked = { row.sacked with len := 0#usize, dropped := 0#u64 }
  r2 : c.retrans.r2_syn_ms = row.retrans.r2_syn_ms
  una_since : c.retrans.una_since = row.retrans.una_since
  probe_since : c.retrans.probe_since = row.retrans.probe_since
  probe_at : c.retrans.probe_at = row.retrans.probe_at
  outstanding_since : c.outstanding_since = row.outstanding_since
  challenge : c.challenge.count.val ≤ c.settings.challenge_limit.val
  cc : c.cc = row.cc
  tx_base_sum : c.tx_base_sum = row.tx_base_sum
  isn : c.incarnation.isn = row.incarnation.isn
  tx_max_len : c.tx_max_len = row.tx_max_len
  rtt_config : c.rtt_config = row.rtt_config
  now_le : row.now.val ≤ c.now.val
  heard : c.last_heard = c.now
  keep_alive_from : c.keep_alive_from = c.now
  from_tw : c.reopen.from_tw = false
  retransmit : c.timers.retransmit = seq.FAR
  persist : c.timers.persist = seq.FAR
  ack : c.timers.ack = seq.FAR
  idle_timer : c.timers.idle = seq.FAR
  keep_alive_at : c.keep_alive_at = seq.FAR
  user_timeout_at : c.user_timeout_at = seq.FAR
  time_wait : c.timers.time_wait = row.timers.time_wait
  wake : c.timers.wake = row.timers.time_wait
  tw_at_far : c.tw_at_far = row.tw_at_far
  keep_alive_owed : c.keep_alive_owed = conn.KeepAlive.No
  owes : c.owes = true
  ack_owed0 : row.ack_owed = false
  ack0 : row.timers.ack = seq.FAR
  deferred0 : (c.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  cold_lim : (c.cold_mask.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val)
  advice : c.retrans.negative_advice_owed = true → row.retrans.negative_advice_owed = true


/-- The restored TIME-WAIT row's `RestoreRow` facts, from the tick's `TwPreserved`, the
tentative reopen's `ReopenNativeFacts`, the restore's cold mask, and what the row
before the arrival had. -/
theorem restoreRow_of {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lw : PoolProofs.Lawful bR bM} {row live tentative : conn.Conn B E} {now1 : U64} {mask : U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts lw live tentative decoded seg live.ends now1)
    (sound : ColdMaskSound { TcpLayerTopTimersTickRto.timeWaitRestoreRow tentative live.incarnation with
      incarnation.cold_mask := mask })
    (deferred : (mask.val &&& conn.COLD_DEFERRED.val) =
      (tentative.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (limited : (mask.val &&& conn.COLD_LIMITED.val) = (live.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val))
    (can : canReopenTw row seg = true)
    (idle : row.idle = conn.Idle.Off ↔ (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR))
    (now : row.now.val ≤ now1.val)
    (kao0 : row.keep_alive_owed = conn.KeepAlive.No) :
    RestoreRow row (restoredRow tentative live.incarnation mask) := by
  obtain ⟨owed0, ack0, recv0, send0, -, -⟩ := canReopen_facts can
  have hNONE : conn.Timers.NONE.retransmit = seq.FAR ∧ conn.Timers.NONE.persist = seq.FAR ∧
      conn.Timers.NONE.ack = seq.FAR ∧ conn.Timers.NONE.idle = seq.FAR := by
    unfold conn.Timers.NONE; exact ⟨rfl, rfl, rfl, rfl⟩
  have settings : tentative.settings = row.settings := facts.settings.trans pres.settings
  refine
    { state := rfl
      generation := facts.generation.trans pres.generation
      bound := facts.bound.trans pres.bound
      cold := sound
      reset := facts.reset.trans pres.reset
      reports := facts.reports.trans pres.reports
      settings := settings
      send := pres.send
      recv := pres.recv
      agreed := pres.agreed
      ends := pres.ends
      send_cold := pres.send_cold
      congestion := pres.congestion
      reduced_until := pres.ecn_red
      rtt := pres.rtt
      idle := ?_
      send_buffer := ?_
      recv_buffer := ?_
      send_len := send0
      recv_len := recv0
      early := ?_
      sacked := ?_
      r2 := congrArg (fun r => r.r2_syn_ms) pres.retrans
      una_since := congrArg (fun r => r.una_since) pres.retrans
      probe_since := congrArg (fun r => r.probe_since) pres.retrans
      probe_at := congrArg (fun r => r.probe_at) pres.retrans
      outstanding_since := pres.outstanding_since
      challenge := ?_
      cc := pres.cc
      tx_base_sum := pres.tx_base_sum
      isn := pres.isn
      tx_max_len := pres.tx_max_len
      rtt_config := pres.rtt_config
      now_le := by show row.now.val ≤ tentative.now.val; rw [facts.now_eq]; exact now
      heard := rfl
      keep_alive_from := rfl
      from_tw := rfl
      retransmit := hNONE.1
      persist := hNONE.2.1
      ack := hNONE.2.2.1
      idle_timer := hNONE.2.2.2
      keep_alive_at := rfl
      user_timeout_at := rfl
      time_wait := pres.time_wait
      wake := pres.time_wait
      tw_at_far := pres.tw_at_far
      keep_alive_owed := pres.probe_clear kao0
      owes := facts.owes
      ack_owed0 := owed0
      ack0 := ack0
      deferred0 := deferred.trans facts.cold_def0
      cold_lim := limited.trans pres.cold_limited
      advice := fun h => by
        change tentative.retrans.negative_advice_owed = true at h
        rw [facts.neg_adv] at h; cases h }
  · show (if (tentative.settings.keep_alive_ms &&& tentative.settings.user_timeout_ms) = seq.FAR
      then conn.Idle.Off else conn.Idle.On) = row.idle
    rw [settings]
    by_cases far : (row.settings.keep_alive_ms &&& row.settings.user_timeout_ms) = seq.FAR
    · simp only [far, ↓reduceIte]; exact (idle.mpr ((and_eq_far_iff _ _).mp far)).symm
    · simp only [far, ↓reduceIte]
      cases hI : row.idle
      · exact absurd ((and_eq_far_iff _ _).mpr (idle.mp hI)) far
      · rfl
  · show { tentative.send_buffer with start := 0#usize, len := 0#usize } = _
    rw [facts.send_buffer, pres.send_buffer]
  · show { tentative.recv_buffer with start := 0#usize, len := 0#usize } = _
    rw [facts.recv_buffer, pres.recv_buffer]
  · show { tentative.early with len := 0#usize, dropped := 0#u64 } =
      { row.early with len := 0#usize, dropped := 0#u64 }
    rw [facts.recv_early, pres.early]
  · show { tentative.sacked with len := 0#usize, dropped := 0#u64 } =
      { row.sacked with len := 0#usize, dropped := 0#u64 }
    rw [facts.sacked, pres.sacked]
  · show (if live.incarnation.challenge.count > tentative.settings.challenge_limit
        then tentative.settings.challenge_limit else live.incarnation.challenge.count).val ≤
      tentative.settings.challenge_limit.val
    split_ifs with hgt
    · exact Nat.le_refl _
    · exact Nat.le_of_not_lt hgt

/-- `ChangedNotBefore` for the restored TIME-WAIT row: every timer but the
TIME-WAIT one is off, and the TIME-WAIT deadline and its anchor are the row's. -/
theorem changedNotBefore_restore
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row c init inc inc2)
    (hNB : NotBeforeInv mem laws s cs l)
    (hst : row.state = .TimeWait) (cst : c.state = .TimeWait)
    (rtx : c.timers.retransmit = seq.FAR) (persist : c.timers.persist = seq.FAR)
    (ack : c.timers.ack = seq.FAR) (idleT : c.timers.idle = seq.FAR)
    (kaAt : c.keep_alive_at = seq.FAR) (utAt : c.user_timeout_at = seq.FAR)
    (tw : c.timers.time_wait = row.timers.time_wait) (wake : c.timers.wake = row.timers.time_wait)
    (twFar : c.tw_at_far = row.tw_at_far)
    (kao : c.keep_alive_owed = conn.KeepAlive.No)
    (rttConfig : c.rtt_config = row.rtt_config)
    (anchor : TcpProtoSpec.twAnchor inc2.agreed inc2.proto = TcpProtoSpec.twAnchor inc.agreed inc.proto) :
    ChangedNotBefore mem laws s' cs' (l ++ evs) at_ c inc2 where
  rto_floor := fun _ hne0 => absurd rtx hne0
  persist_floor := fun _ hne0 => absurd persist hne0
  persist_at_una := fun _ hne0 => absurd persist hne0
  time_wait_exact := fun _ _ => by
    have hlive : row.state ≠ .Closed := by rw [hst]; intro h; cases h
    have h0 := hNB.time_wait_exact at_ row inc (active_before H hlive) hst
    rw [tw, twFar, anchor]
    exact h0
  time_wait_only := fun h => absurd cst h
  user_timeout_valid := fun h => absurd utAt h
  idle_positive_and_eligible := fun h => absurd idleT h
  idle_deadlines_exact := by
    have hkd : keepAliveDeadline c = seq.FAR.val := by unfold keepAliveDeadline; simp [cst]
    have hut : userTimeoutDeadline c = seq.FAR.val := by unfold userTimeoutDeadline; simp [cst]
    refine ⟨by rw [idleT, kaAt, utAt, Nat.min_self], fun _ => kao, fun _ => ⟨kaAt, utAt, kao⟩,
      fun _ => ⟨by rw [kaAt, hkd], by rw [utAt, hut]⟩, KaOwedDue.of_no kao⟩
  rtt_min_floor := by rw [rttConfig]; exact hNB.rtt_min_floor at_ row H.slot
  timers_wake_eq := by
    have hle : row.timers.time_wait.val ≤ seq.FAR.val := by
      have hb := row.timers.time_wait.hBounds
      have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
      change row.timers.time_wait.val < 2 ^ 64 at hb
      omega
    rw [wake, rtx, ack, tw, persist, idleT]
    omega

/-- `ChangedDue` for the restored TIME-WAIT row: it owes (the queued reset), and the
row before owed no ACK, ran no ACK timer, and the new log adds no ACK obligation. -/
theorem changedDue_restore
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row c init inc inc2)
    (hDue : DueInv mem laws s cs l)
    (hst : row.state = .TimeWait)
    (owes : c.owes = true)
    (owed0 : row.ack_owed = false) (ack0 : row.timers.ack = seq.FAR)
    (hack : NoNewAck inc inc2)
    (hsnd : sndState inc2.agreed inc2.proto = sndState inc.agreed inc.proto)
    (hunamax : row.send.una = row.send.max) (eSend : c.send = row.send) :
    ChangedDue mem laws s' cs' (l ++ evs) at_ c inc2 where
  owed_conn_replies := fun _ _ => Or.inl owes
  active_open_syn_due := fun _ _ _ => Or.inl (Or.inl owes)
  ack_deadline_armed := fun idx rx hact hidx hneeds hno_ack => by
    have hlive : row.state ≠ .Closed := by rw [hst]; intro h; cases h
    obtain ⟨hidx0, hneeds0, hno0⟩ := hack idx rx hidx hneeds hno_ack
    obtain ⟨_, _, _, hdisj⟩ :=
      hDue.ack_deadline_armed at_ row inc idx rx (active_before H hlive) hidx0 hneeds0 hno0
    rcases hdisj with ⟨ha, _⟩ | ⟨ha, _, _⟩ | ⟨ht, _⟩
    · rw [owed0] at ha; cases ha
    · rw [owed0] at ha; cases ha
    · exact absurd ack0 ht
  unacked_rto_armed := fun t0 _ heo => by
    have hlive : row.state ≠ .Closed := by rw [hst]; intro h; cases h
    rw [earliestOutstanding_congr hsnd] at heo
    have hlt := (hDue.unacked_rto_armed at_ row inc t0 (active_before H hlive) heo).1
    rw [hunamax] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  unacked_retransmit_armed := fun _ hlt => by
    rw [eSend, hunamax] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  zwp_armed := fun _ _ _ _ => ⟨fun _ => Or.inl (Or.inl owes), fun _ => Or.inl (Or.inl owes)⟩
  fin_queued_progress := fun _ _ => Or.inl (Or.inl owes)
  fin_queued_ready := fun _ _ _ _ _ => Or.inl owes
  unsent_progress := fun _ _ _ _ _ => Or.inl (Or.inl owes)
  pending_reset_tracked := fun _ => owes

/-- A ring with its start and length reset to 0 is well formed on the same storage. -/
theorem ringWf_reset {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (wf : RingWf lw r) :
    RingWf lw { r with start := 0#usize, len := 0#usize } := by
  obtain ⟨half, _, _, _⟩ := wf
  exact ⟨half, by simp, fun pos => by simpa using pos, fun _ => by simp⟩

/-- `ChangedRows` for the restored TIME-WAIT row. -/
theorem changedRows_restore {config : memory.Config} {key : Std.Array U8 32#usize}
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row c init inc inc2)
    (hRows : RowsInv mem laws config key s cs l)
    (hst : row.state = .TimeWait) (cst : c.state = .TimeWait)
    (cold : ColdMaskSound c)
    (eReset : c.reset = row.reset) (eReports : c.reports = row.reports)
    (eSettings : c.settings = row.settings)
    (eSend : c.send = row.send) (eRecv : c.recv = row.recv) (eAgreed : c.agreed = row.agreed)
    (eEnds : c.ends = row.ends) (eSendCold : c.send_cold = row.send_cold)
    (eCongestion : c.congestion = row.congestion) (eRtt : c.rtt = row.rtt)
    (eIdle : c.idle = row.idle) (eIsn : c.incarnation.isn = row.incarnation.isn)
    (sbuf : c.send_buffer = { row.send_buffer with start := 0#usize, len := 0#usize })
    (rbuf : c.recv_buffer = { row.recv_buffer with start := 0#usize, len := 0#usize })
    (hsb0 : row.send_buffer.len = 0#usize) (hrb0 : row.recv_buffer.len = 0#usize)
    (eEarly : c.early = { row.early with len := 0#usize, dropped := 0#u64 })
    (eSacked : c.sacked = { row.sacked with len := 0#usize, dropped := 0#u64 })
    (r2 : c.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (unaSince : c.retrans.una_since = row.retrans.una_since)
    (probeSince : c.retrans.probe_since = row.retrans.probe_since)
    (outSince : c.outstanding_since = row.outstanding_since)
    (chal : c.challenge.count.val ≤ c.settings.challenge_limit.val)
    (eCc : c.cc = row.cc) (eTxSum : c.tx_base_sum = row.tx_base_sum)
    (eTxLen : c.tx_max_len = row.tx_max_len) (eRttConfig : c.rtt_config = row.rtt_config)
    (now : row.now.val ≤ c.now.val) (heard : c.last_heard = c.now) (kaf : c.keep_alive_from = c.now)
    (fromTw : c.reopen.from_tw = false)
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) c inc2)
    (hsyns : TcpProtoSpec.crossingSyns inc2.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty)) :
    ChangedRows mem laws config key s' cs' (l ++ evs) at_ c inc2 := by
  have hlive : row.state ≠ .Closed := by rw [hst]; intro h; cases h
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hid : slotRecordId at_ c = slotRecordId at_ row := TcpLayerTopFrameHost.recordId_eq H
  have hmatchc : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ c) c inc2 := by
    rw [hid]; exact hmatch'
  have hwf := hRows.slot_wf at_ row H.slot
  have clive : c.state ≠ .Closed := by rw [cst]; exact conn.State.noConfusion
  have csbl : c.send_buffer.len = row.send_buffer.len := by rw [sbuf, hsb0]
  have crbl : c.recv_buffer.len = row.recv_buffer.len := by rw [rbuf, hrb0]
  have crbs : c.recv_buffer.storage = row.recv_buffer.storage := by rw [rbuf]
  have csbs : c.send_buffer.storage = row.send_buffer.storage := by rw [sbuf]
  have htext : textStart c = textStart row := by unfold textStart; rw [eSend]
  refine
    { cold_mask_sound := cold
      live_no_reset := fun _ => eReset.trans (hRows.live_no_reset at_ row H.slot hlive)
      live_no_close_report := fun _ => by
        rw [eReports]; exact hRows.live_no_close_report at_ row H.slot hlive
      est_fin_none := fun h => absurd cst (by rw [h]; intro h'; cases h')
      est_recv_fin := fun h => absurd cst (by rw [h]; intro h'; cases h')
      rx_shift_eq := by rw [crbs]; exact hRows.rx_shift_eq at_ row H.slot
      retrans_limits_wf := r2.trans (hRows.retrans_limits_wf at_ row H.slot)
      syn_una_iss_sync := fun _ => by
        rw [cst, eSend]; rw [← hst]; exact hRows.syn_una_iss_sync at_ row H.slot hft
      ts_offset_sync := fun _ => by
        rw [eSendCold, eEnds]; exact hRows.ts_offset_sync at_ row H.slot hft
      receive_shift_sync := fun _ => by
        rw [cst, eAgreed]; rw [← hst]; exact hRows.receive_shift_sync at_ row H.slot hft
      pre_sync_clean := ⟨fun h => absurd cst (by rw [h]; intro h'; cases h'),
        fun h => absurd cst (by rw [h]; intro h'; cases h'),
        fun h => absurd cst (by rw [h]; intro h'; cases h')⟩
      send_max_le_buf := fun _ => by
        rw [htext, csbl, eSend]; exact hRows.send_max_le_buf at_ row H.slot hft
      reopen_no_syn_data := fun y m0 hcar =>
        hRows.reopen_no_syn_data _ H.match0.in_names inc (TcpLayerTopFrameHost.inc_mem H) y m0
          (by rw [← H.start_eq, ← H.carried_eq]; exact hcar)
      listen_start_clean := fun next =>
        (TcpLayerTopFrameHostRows.nextStart_ne_listen _ hmatch'.not_ended next).elim
      all_syns_ws := hsyns
      slot_wf := ?_
      closed_inc_ended := fun hno =>
        (hno ⟨at_, _, TcpLayerTopFrameHost.slot_at H, clive, rfl, hmatchc⟩).elim
      reopen_saved_sync := fun _ h => by rw [fromTw] at h; cases h }
  have a1 := hwf.recv_ring
  have a2 := hwf.send_ring
  have a3 := hwf.recv_storage
  have a4 := hwf.send_storage
  have a5 := hwf.early_rows
  have a6 := hwf.sacked_rows
  have a9 := hwf.ack_delay_le
  have a10 := hwf.challenge_le
  have a11 := hwf.keep_alive_ms_ok
  have a12 := hwf.user_timeout_ms_ok
  have a13 := hwf.idle_off_iff
  have hft0 := hwf.connected
  refine ⟨?_, ?_, by rw [crbs]; exact a3, by rw [csbs]; exact a4, by rw [eEarly]; exact a5,
    by rw [eSacked]; exact a6, ?_, ?_, by rw [show c.ack_delay_ms = row.ack_delay_ms from
      congrArg conn.Settings.ack_delay_ms eSettings]; exact a9, chal,
    by rw [show c.keep_alive_ms = row.keep_alive_ms from
      congrArg conn.Settings.keep_alive_ms eSettings]; exact a11,
    by rw [show c.user_timeout_ms = row.user_timeout_ms from
      congrArg conn.Settings.user_timeout_ms eSettings]; exact a12,
    by rw [eIdle, show c.keep_alive_ms = row.keep_alive_ms from
      congrArg conn.Settings.keep_alive_ms eSettings, show c.user_timeout_ms = row.user_timeout_ms from
      congrArg conn.Settings.user_timeout_ms eSettings]; exact a13,
    fun h => absurd cst (by rw [h]; intro h'; cases h'),
    fun h => absurd cst (by rw [h]; intro h'; cases h'), fun _ => ?_⟩
  · rw [rbuf]; exact ringWf_reset _ _ a1
  · rw [sbuf]; exact ringWf_reset _ _ a2
  · unfold TcpLayerSackInv.SackBoardInv
    rw [eSacked]
    exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) row.sacked _ _ _ rfl
  · rw [eEarly]
    exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) row.early _ _ _ rfl
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
      f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, -, -, -, hg⟩ := hft0 hft
    refine ⟨by rw [eSend]; exact f1, by rw [eSend]; exact f2, by rw [eSend]; exact f3,
      by rw [eSend]; exact f4, by rw [eSend]; exact f5,
      slotSpan_of_eqs f6 eSend (by rw [sbuf]; exact Nat.zero_le _) eIsn,
      by rw [eSend]; exact f7, by rw [eSend]; exact f8, by rw [eAgreed]; exact f9,
      by rw [eAgreed]; exact f10, by rw [eRecv]; exact f11, by rw [eRecv]; exact f12,
      by rw [eRecv]; exact f13, by rw [eRecv]; exact f14, by rw [eRecv, eAgreed]; exact f15,
      by rw [eRecv]; exact f16, by rw [eRttConfig]; exact f17, by rw [eRtt]; exact f18,
      by rw [eRtt]; exact f19, by rw [eRtt]; exact f20, by rw [kaf],
      by rw [unaSince]; exact Nat.le_trans f22 now,
      by rw [outSince]; exact Nat.le_trans f23 now, by rw [heard], ?_,
      by rw [eCongestion, eCc]; exact f26, ?_, by rw [eRecv, crbs, crbl]; exact f28,
      by rw [probeSince]; exact f29.imp_right (fun h => Nat.le_trans h now),
      inc2, TcpLayerTopFrameHost.getLast_at H, hmatchc, by rw [H.generation_eq]; exact hg⟩
    · unfold TxChecksumAndMtuOk at f25 ⊢
      rw [eEnds, eTxSum, eTxLen]; exact f25
    · intro at' hfin
      rw [eSend] at hfin
      rw [htext, csbl, eSend]
      exact f27 at' hfin

theorem noRoom_step_rel {M Bf Rn Rw Ow : Type}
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
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hcn : c.now.val ≤ s'.clock.val)
    (anchor : twAnchor inc.agreed ((inc.proto ++ [.received x]) ++ [.sent (rstTx net x.seg
      ((tcpHostForm config.receive_bytes key).clock l now) stamp hold (tsval := tsval))]) =
        twAnchor inc.agreed inc.proto)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c))
    -- The state-specific match of the row against its log after the arrival and the reset:
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [.connRstOwe ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
        inc.pair x m (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold
          (tsval := tsval)) more])
      (slotRecordId at_ row) c
      (rstInc inc x m (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now)
        stamp hold (tsval := tsval)) more)) :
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
      hmatch' hsyns)
    (changedPairs_of_same H hRows R.ends (R.state.trans hst.symm) R.bound)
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


/-- `TcpLayerTopCloseArriveTwRfc.timeWait_silent_timestamp` for any receive but
`process`: such a receive keeps the recorded timestamp and can only age its validity. -/
theorem timeWait_np_timestamp {a : Agreed} {p : List Event} {x : Rx} {c : TsConn}
    (np : x.d.action ≠ .process) (read : tsState a p = some c)
    (allowed : InvalidateOk a p x)
    (past : c.st.tsRecentValid = false → tsIdleLimitMs < x.t - c.lastRecordMs) :
    ∃ after, tsState a (p ++ [.received x]) = some after ∧
      after.st.tsRecent = c.st.tsRecent ∧
      after.st.lastAckSent = c.st.lastAckSent ∧
      after.lastRecordMs = c.lastRecordMs ∧
      (after.st.tsRecentValid = false → tsIdleLimitMs < x.t - after.lastRecordMs) := by
  have append : tsState a (p ++ [.received x]) = (rxEffect a (some c) p x).2 := by
    unfold tsState at read ⊢
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, read]
    rfl
  rw [append]
  have notProcess : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr np
  unfold rxEffect
  simp only [notProcess, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases peer : (peerSyn p).isNone = true
  · simp only [peer, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, past⟩
  · simp only [peer, ↓reduceIte]
    cases stamps : tsOkNow a p
    · simp only [stamps, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, past⟩
    · simp only [stamps, ↓reduceIte]
      cases invalid : x.d.invalidate
      · simp only [invalid, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, rfl, rfl, rfl, past⟩
      · simp only [invalid, ↓reduceIte]
        refine ⟨_, rfl, rfl, rfl, rfl, fun _ => ?_⟩
        unfold InvalidateOk at allowed
        rw [read] at allowed
        by_cases enabled : (a.pawsEnabled && tsOkNow a p && !x.seg.header.flags.rst) = true
        · simp only [enabled, ↓reduceIte] at allowed
          exact allowed.2 invalid
        · simp [enabled, invalid] at allowed

/-- After the TIME-WAIT state, a reset sent keeps `twAnchor`. -/
theorem twAnchor_snoc_sent_tw {a : Agreed} {p : List Event} (tx : Tx)
    (tw : timeWait a p = true) : twAnchor a (p ++ [.sent tx]) = twAnchor a p := by
  unfold twAnchor
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [tw]

end TcpLayerTopCloseArriveTwNoRoom

/-! ## Row records across the TIME-WAIT no-room restore

Moved unchanged from `TcpLayerTopRowsInvPlusClose` (same namespace), so the no-room finisher
below can name its records step. -/

namespace TcpLayerTopRowsInvPlusClose

open TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseArriveTwNoRoom
open TcpLayerTopCloseArriveReopen
open TcpLayerTopHandshakeConnRstStep (rstInc)

section TwNoRoom
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Field equalities and bounds on `restoredRow tentative live.incarnation mask` needed by
`RowRecords` beyond `RestoreRow`. -/
theorem restoredRow_reads_fields {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row live tentative : conn.Conn B E} {now1 : U64} {mask : U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (pres : TwPreserved row live now1)
    (_facts : ReopenNativeFacts lwB live tentative decoded seg live.ends now1) :
    let c := TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow tentative live.incarnation mask
    c.retrans.first_handoff = row.retrans.first_handoff ∧
    c.retrans.probe_seen = row.retrans.probe_seen ∧
    c.probe_answered = row.probe_answered ∧
    c.ecn.ece_owed = row.ecn.ece_owed ∧
    c.karn = row.karn ∧
    c.challenge.window_ms = row.challenge.window_ms ∧
    c.challenge.count.val ≤ row.challenge.count.val ∧
    (live.probes_unanswered = 0#u8 → c.probes_unanswered = 0#u8) ∧
    (row.incarnation.last_send.val ≤ live.incarnation.last_send.val →
      row.incarnation.last_send.val ≤ c.incarnation.last_send.val) := by
  dsimp only [TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow,
    TcpLayerTopTimersTickRto.timeWaitRestoreRow]
  refine ⟨congrArg (·.first_handoff) pres.retrans, congrArg (·.probe_seen) pres.retrans,
    pres.probe_answered, pres.ecn_ece, pres.karn,
    congrArg (·.window_ms) pres.challenge, ?_, id, id⟩
  show (if live.incarnation.challenge.count > tentative.settings.challenge_limit
      then tentative.settings.challenge_limit else live.incarnation.challenge.count).val ≤
    row.challenge.count.val
  have hcnt : live.incarnation.challenge.count.val = row.challenge.count.val :=
    congrArg (fun ch => ch.count.val) pres.challenge
  by_cases hgt : live.incarnation.challenge.count > tentative.settings.challenge_limit
  · have hlt : tentative.settings.challenge_limit.val < live.incarnation.challenge.count.val := hgt
    simp only [hgt, ↓reduceIte]
    omega
  · simp only [hgt, ↓reduceIte]
    omega

/-- `entries (rstInc inc x m tx more).log` expands to `entries inc.log ++ [.received x m, .sent tx more]`. -/
theorem rstInc_entries (inc : Inc Msg) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) :
    entries (rstInc inc x m tx more).log = entries inc.log ++ [.received x m, .sent tx more] := by
  unfold rstInc TcpLayerTopRecoverable.extendLast
  show entries (inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)])) =
    entries (inc.carried ++ inc.own) ++ [.received x m, .sent tx more]
  rw [← List.append_assoc, closeEntries_snoc_entry,
    ← List.append_assoc, closeEntries_snoc_entry, List.append_assoc]
  rfl

/-- `(rstInc inc x m tx more).proto` expands to `(inc.proto ++ [.received x]) ++ [.sent tx]`. -/
theorem rstInc_proto (inc : Inc Msg) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) :
    (rstInc inc x m tx more).proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
  change proj (entries (rstInc inc x m tx more).log) = _
  have hsplit : entries (rstInc inc x m tx more).log =
      (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [rstInc_entries]; simp
  rw [hsplit, proj_snoc_sent, proj_snoc_received]
  rfl

/-- `RowRecovery` preserved across `RestoreRow row c` and `rstInc inc x m tx more`
(`TIME-WAIT` no-room `<RST>` reply). -/
theorem rowRecovery_tw_noRoom {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowRecovery row inc)
    (oldHandoff : row.state = .TimeWait → row.retrans.first_handoff = .None)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (fastUna : TcpLayerTopRowReads.FastUnaLe row)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (htx_rst : tx.seg.header.flags.rst = true) (hkarn : c.karn = row.karn) :
    RowRecovery c (rstInc inc x m tx more) := by
  let inc2 := rstInc inc x m tx more
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hag : inc2.agreed = inc.agreed := rfl
  have hent12 : entries inc2.log = (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [rstInc_entries]; simp
  have hsnd_rx : sndState inc.agreed (proj (entries inc.log) ++ [.received x]) =
      sndState inc.agreed (proj (entries inc.log)) :=
    TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess inc.agreed (proj (entries inc.log)) x hx_ne
  have hidle_p : (sndState inc.agreed (proj (entries inc.log))).una =
      (sndState inc.agreed (proj (entries inc.log))).nxt := by
    change (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
    rw [hu, hnxt, huna_max]
  have hu_rx : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      (sndState inc.agreed (proj (entries inc.log))).una := by
    rw [hsnd_rx]
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false :=
    acksNew_false_of_una_eq inc.agreed _ x hu_rx
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false :=
    isDuplicateAck_false_of_idle inc.agreed _ x hidle_p
  have hnot_syn : tx.seg.isSyn = false := by simp [Segment.isSyn, htx_syn]
  have flight0 : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := by
    simp [earliestOutstanding, hidle_p]
  refine
    TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [R.send, huna_max]))
    { r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle_append
        (es := [.received x m, .sent tx more]) hag (rstInc_entries inc x m tx more)
        (by simp) flight0 ((old.handoff_sync h4t huna_max).2 (oldHandoff htw))
        (Nat.le_of_eq (by rw [R.send, huna_max])) (by rw [hhandoff]; exact oldHandoff htw)
      iw_count := TcpLayerTopRowIwCount.IwCount.of_tw R.state
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_tw R.state
      newreno_sync := fun _ hsyn => by
        rw [R.send] at hsyn
        have hnre1 : newRenoRecoveryEnd inc.agreed (entries inc.log ++ [.received x m]) =
            newRenoRecoveryEnd inc.agreed (entries inc.log) := by
          rw [newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]; simp
        have hnre2 : newRenoRecoveryEnd inc2.agreed (entries inc2.log) =
            newRenoRecoveryEnd inc.agreed (entries inc.log) := by
          rw [hag, hent12, newRenoRecoveryEnd_snoc_sent, hnot_syn, Bool.and_false]
          simp [hnre1]
        rw [hnre2, R.congestion, R.send]
        exact old.newreno_sync h4t hsyn
      limited_sync := fun _ _ hep hdup => by
        have hlim : limitedSent inc2.agreed (entries inc2.log) =
            limitedSent inc.agreed (entries inc.log) := by
          rw [hag, hent12, limitedSent_snoc_sent_empty _ _ tx more htx_data,
            limitedSent_snoc_received_old inc.agreed _ x m hno_ack]
        have hlep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          rwa [hag, hent12, lossEpisode_fst_snoc_sent,
            lossEpisode_fst_snoc_received_old inc.agreed _ x m hno_ack] at hep
        have hda : dupAcks inc.agreed (entries inc.log) < 3 := by
          rwa [hag, hent12, dupAcks_snoc_sent,
            dupAcks_snoc_received_idle inc.agreed _ x m hidle_p hu_rx] at hdup
        rw [hlim, R.send_cold]
        exact old.limited_sync h4t hest hlep hda
      rto_sync := fun _ hsyn rp hrp => by
        rw [R.send] at hsyn
        have hrto2 : rtoRecoveryPoint inc2.agreed (entries inc2.log) =
            rtoRecoveryPoint inc.agreed (entries inc.log) := by
          rw [hag, hent12, rtoRecoveryPoint_snoc_sent, rtoRecoveryPoint_snoc_received, hno_ack]
          cases rtoRecoveryPoint inc.agreed (entries inc.log) <;> simp
        rw [hrto2] at hrp
        rw [R.congestion, R.send]
        exact old.rto_sync h4t hsyn rp hrp
      handoff_sync := fun _ _ => by
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        have hfh' : c.retrans.first_handoff = .None := hhandoff.trans hfh0
        have hdef0 : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
          (old.handoff_sync h4t huna_max).2 hfh0
        have hdef2 : deferredRtoOrigin inc2.agreed (entries inc2.log) = none := by
          rw [hag, hent12, deferredRtoOrigin_snoc_sent]
          exact deferredRtoOrigin_snoc_received_none inc.agreed _ x m
            (earliestOutstanding_none_of_idle inc.agreed _ hidle_p) hdef0
        rw [hfh']
        exact ⟨(fun h => by cases h), fun _ => hdef2⟩
      syn_resent_timeout := fun hss => absurd hss (by rw [R.state]; exact conn.State.noConfusion)
      karn_unsampled := karnUnsampled_frame_rst (es := [Entry.received x m, Entry.sent tx more])
        old.karn_unsampled (fun _ => h4t)
        (by rw [R.agreed]) (fun _ => hkarn) (Nat.le_of_eq (by rw [R.send]))
        (Nat.le_of_eq (by rw [R.send])) hag (by rw [hent12]; simp)
        (fun e he z m' h' => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
          rcases he with rfl | rfl
          · cases h'
          · cases h'; exact htx_rst)
      spec_round := by
        intro _ _ _ fast
        rw [R.congestion] at fast
        exact (TcpLayerTopRowRecovery.not_fast_of_idle_row old fastUna h4t hiss_max
          (congrArg UScalar.val huna_max) fast).elim
      fast_gate := TcpLayerTopRowRecovery.FastGate.of_kept_not_fast old.fast_gate (fun _ => h4t)
        (by rw [R.state, htw]) (by rw [R.send]) (by rw [R.send]) (by rw [R.congestion])
        (by rw [R.congestion]) (by rw [R.agreed])
        (fun hl => hl.of_bit (by rw [R.send_cold]) R.cold_lim)
        (by
          rw [R.congestion]
          exact TcpLayerTopRowRecovery.not_fast_of_idle_row old fastUna h4t hiss_max
            (congrArg UScalar.val huna_max))
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by
        rw [hag, hent12, dupAcks_snoc_sent,
          dupAcks_snoc_received_idle inc.agreed _ x m hidle_p hu_rx]
        exact old.dup_idle h4t huna_max)
      resent_sync := ResentSync.of_idle (Nat.le_of_eq (by rw [R.send, huna_max]))
        (by rw [R.send_cold, R.send]; exact (old.resent_sync h4t).2.1)
        (by rw [R.send_cold, R.send]; exact (old.resent_sync h4t).2.2.1)
        (by
          rw [hag, hent12, TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_sent]
          dsimp only
          rw [timerResentPosition_snoc_received_bit _ _ _ _ _ hno_ack]
          exact old.resent_sync.bit_off h4t (Nat.le_of_eq (by rw [huna_max])))
        (by rw [R.congestion]; exact old.resent_sync.not_timeout h4t (Nat.le_of_eq (by rw [huna_max])))
      rto_est_sync := rtoEst_of_same old.rto_est_sync (fun _ => h4t) R.rtt
        (by rw [hag, rstInc_entries, rtoAfter_estimate_append _ _ _ _
              (fun e he => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl <;> exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩)])
      last_send_sync := lastSendLe_of old.last_send_sync (fun _ => h4t) hlast_send
        (fun t0 ht0 => Or.inl (by
          rw [hent12, lastTextSendAt_snoc_sent_empty _ tx more htx_data,
            lastTextSendAt_snoc_received] at ht0
          exact ht0))
      deferred_origin := fun _ =>
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        have hdef1 : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) = none :=
          deferredRtoOrigin_snoc_received_none inc.agreed _ x m
            (earliestOutstanding_none_of_idle inc.agreed _ hidle_p)
            ((old.handoff_sync h4t huna_max).2 hfh0)
        DeferredOriginRowInv.of_timeWait
          R.state
          (hhandoff.trans hfh0)
          (by
            rw [hag, hent12]
            exact TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
              (TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
                (old.deferred_origin h4t).syn_prefix_sync hdef1)
              (by rw [deferredRtoOrigin_snoc_sent]; exact hdef1))
          ((old.deferred_origin h4t).idle_probe_far.of_send (fun _ => h4t) R.send hhandoff
            R.probe_since)
      una_since_far := fun _ hcase _ => by
        rcases hcase with hflt | hd
        · rw [R.send, huna_max] at hflt
          exact absurd hflt (Nat.lt_irrefl _)
        · rw [hhandoff, oldHandoff htw] at hd; cases hd }

/-- `RowReads` preserved across `RestoreRow row c` and `rstInc inc x m tx more`
(`TIME-WAIT` no-room `<RST>` reply). -/
theorem rowReads_tw_noRoom {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowReads row inc)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (huna_max : row.send.una = row.send.max)
    (hnt : row.congestion.recovery ≠ .Timeout) :
    RowReads c (rstInc inc x m tx more) := by
  let inc2 := rstInc inc x m tx more
  have hst_eq : c.state = row.state := R.state.trans htw.symm
  have hag : inc2.agreed = inc.agreed := rfl
  have hent : entries inc2.log = entries inc.log ++ [.received x m, .sent tx more] :=
    rstInc_entries inc x m tx more
  have hproto : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] :=
    rstInc_proto inc x m tx more
  have hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark inc2.proto = true := by
    intro hm
    have hm1 : TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = TcpProtoSpec.ecnMayMark inc.proto :=
      (TcpLayerTopDataArriveRfcCore.ecn_observers_snoc_nonProcess inc.agreed inc.proto x hx_ne hnc).2.1
    rw [hproto]
    refine ecnMayMark_append (inc.proto ++ [.received x]) [.sent tx] ?_
      (fun e he => ⟨tx, List.mem_singleton.mp he⟩) (hm1.trans hm)
    intro y hy
    simp [txs, Event.tx?] at hy
    subst hy
    simp [Segment.isSyn, htx_syn]
  have hchal_base := challengeSync_of_append (row := row)
    (row' := { c with incarnation.challenge := row.challenge })
    (es := [.received x m, .sent tx more])
    old.challenge_sync hst_eq R.now_le rfl
  -- The row stays in TIME-WAIT: only the clauses TIME-WAIT leaves to prove.
  refine RowReads.of_states [.TimeWait] (state_mem_single (hst_eq.trans htw)) ?_
  states_rest
  case fin_past_iss =>
    exact finPastIss_of_send old.fin_past_iss (fun f => hst_eq ▸ f) R.send
  case closing_tw_early =>
    -- the restore empties the out-of-order runs
    exact fun _ => (congrArg (·.len) R.early).trans rfl
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_not_timeout (fun t => hnt (by rw [← R.congestion]; exact t))
  case fast_una_le =>
    exact fastUnaLe_of_same old.fast_una_le hst_eq R.congestion (by rw [R.send])
  case cwnd_le_largest =>
    exact cwndLeLargest_of_same old.cwnd_le_largest hst_eq R.congestion
  case cwnd_floor =>
    exact TcpLayerTopRowReads.cwndFloor_of_same old.cwnd_floor hst_eq R.congestion
      (congrArg (·.una) R.send) (congrArg (·.iss) R.send) R.probe_at
  case mss_pos =>
    exact mssPos_of_same old.mss_pos hst_eq R.congestion
  case fast_recover_lt_ru =>
    exact fastRecoverLtRu_of_same old.fast_recover_lt_ru hst_eq R.agreed R.congestion
      R.reduced_until
  case ka_off_probes =>
    exact kaOffProbes_of_zero hprobes0
  case tw_probes_zero =>
    exact twProbesZero_of_zero hprobes0
  case ecn_off_quiet =>
    exact ecnOffQuiet_of_same old.ecn_off_quiet hst_eq
      (by rw [R.agreed]) hece
  case ecn_may_mark =>
    exact ecnMayMark_of_mono old.ecn_may_mark hst_eq
      (by rw [R.agreed])
      (fun _ => ecnMayMarkReady_of_not_synRecv (by rw [htw]; exact conn.State.noConfusion)) hmay
  case tw_no_handoff =>
    exact twNoHandoff_of_same old.tw_no_handoff hst_eq hhandoff
  case challenge_sync =>
    exact fun four => by
      obtain ⟨hw, hc⟩ := hchal_base four
      refine ⟨by rw [hchal_win]; exact hw, fun rb k => ?_⟩
      rw [hag, hent, hchal_win]
      exact Nat.le_trans hchal_cnt (hc rb k)
  case probe_sync =>
    exact probeSync_of_same old.probe_sync hst_eq hprobe_seen hprobe_ans
      (by rw [hag, hproto, effProbeAny_snoc_sent_nonProbe _ _ tx
            (isEffProbe_false_of_empty _ _ tx.seg htx_data),
            effProbeAny_snoc_received])
  case shift_off =>
    exact shiftOff_of_same old.shift_off hst_eq
      (by rw [R.agreed]) (by rw [R.agreed])
  case rto_armed =>
    exact rtoArmed_of_una_eq_max (by rw [R.send]; exact huna_max)

/-- `RowRecords` preserved across `RestoreRow row c` and `rstInc inc x m tx more`. -/
theorem rowRecords_tw_noRoom
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (htx_rst : tx.seg.header.flags.rst = true) (hkarn : c.karn = row.karn) :
    RowRecords lwE c (rstInc inc x m tx more) :=
  ⟨rowRecovery_tw_noRoom old.1 old.2.1.tw_no_handoff htw R hest hhandoff hlast_send
      huna_max hiss_max old.2.1.fast_una_le hu hnxt hx_ne htx_syn htx_data htx_rst hkarn,
   rowReads_tw_noRoom old.2.1 htw R hprobes0 hhandoff hprobe_seen hprobe_ans hece
      hchal_win hchal_cnt hx_ne hnc htx_syn htx_data huna_max
      (fun t => absurd ((old.1.resent_sync (TcpLayerTopRowReads.four_of_timeWait htw)).2.2.2.2 t)
        (by rw [huna_max]; exact Nat.lt_irrefl _)),
   RowPathCong.of_idle (fun _ => R.state),
   RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [R.send]; have := congrArg UScalar.val huna_max; omega)) (by rw [R.sacked]; rfl) (fun _ => by
     show sackedBlocksSinceRto inc.agreed (entries (rstInc inc x m tx more).log) = []
     rw [rstInc_entries, TcpLayerTopRowSack.sackedBlocks_append inc.agreed _ _
       (fun e he t h => by
         simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
         rcases he with rfl | rfl <;> cases h)
       (fun e he x' m' h => by
         simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
         rcases he with rfl | rfl
         · cases h
           exact hx_ne
         · cases h)]
     exact old.2.2.2.hist_nil_of_una_eq_max (by rw [htw]; trivial) (by rw [huna_max]))⟩

/-- `LastRecords` preserved across `RestoreRow row c` onto `init ++ [rstInc inc x m tx more]`. -/
theorem lastRecords_tw_noRoom
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : LastRecords lwE row (init ++ [inc]))
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (htx_rst : tx.seg.header.flags.rst = true) (hkarn : c.karn = row.karn) :
    LastRecords lwE c (init ++ [rstInc inc x m tx more]) :=
  old.of_snoc
    (ReopenKept.of_not_synReceived (by rw [R.state]; exact conn.State.noConfusion))
    (fun r => rowRecords_tw_noRoom r htw R hest hprobes0 hhandoff hprobe_seen hprobe_ans hece
      hlast_send hchal_win hchal_cnt huna_max hiss_max hu hnxt hx_ne hnc htx_syn htx_data htx_rst hkarn)

/-- `RecordsInv` preserved across a single-slot `TIME-WAIT` no-room restore step. -/
theorem recordsInv_tw_noRoom {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c))
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [rstInc inc x m tx more])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (htx_rst : tx.seg.header.flags.rst = true) (hkarn : c.karn = row.karn) :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c = slotRecordId at_ row :=
    recordId_of_generation R.generation
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_tw_noRoom last htw R hest hprobes0 hhandoff hprobe_seen hprobe_ans hece
    hlast_send hchal_win hchal_cnt huna_max hiss_max hu hnxt hx_ne hnc htx_syn htx_data htx_rst hkarn

end TwNoRoom

end TcpLayerTopRowsInvPlusClose

namespace TcpLayerTopCloseArriveTwNoRoom

section top
open TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseArriveTimeWait

theorem arrive_phase3_timeWait_noRoom_taken {M Bf Rn Rw Ow : Type}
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
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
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
  have hrow_get : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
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
      have hfar_v : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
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
      (TcpLayerTopCloseArriveSpec.arrive_has_spec seg.flags arrive.ACK))
  have bitRst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) :=
    TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst seg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec seg.flags arrive.RST))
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
    ⟨pres.ecn_ece, pres.ecn_cwr, pres.ecn_red⟩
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

theorem arrive_phase3_timeWait_noRoom {M Bf Rn Rw Ow : Type}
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
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := hrel.witness
  exact (arrive_phase3_timeWait_noRoom_taken mem laws config key now b hrel htarg htw
    hnot_tw hnot_ut unicast farRto noRoom room offerRead hR hRows hNb hDue).toTaken.toArriveObl

/-- An empty reset ring has room for a refused reopen. An inbound reset
uses the ordinary TIME-WAIT path without consulting that room. Each exit carries the
records step from the witness `cs`. -/
theorem arrive_phase3_timeWait_empty_or_rst_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (target : TargetsRow mem s b i row hasFin) (state : row.state = .TimeWait)
    (notDue : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (notTimeout : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (unicast : DestinationUnicast b) (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l)
    (emptyOrRst : s.owed_len.val = 0 ∨
      ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (ordinary : (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
      reopenTwScope row seg = false) → TimeWaitTakenRecords mem laws config key s cs l h now b) :
    TimeWaitTakenRecords mem laws config key s cs l h now b := by
  rcases emptyOrRst with empty | rst
  · have room : s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) := by
      intro full
      have positive := rel.clock_inv.owed_cap_pos
      have capacity := congrArg UScalar.val full
      rw [empty, Slice.len_val] at capacity
      omega
    exact TcpLayerTopCloseArriveReopen.timeWait_reopen_cases target ordinary
      (fun stale => arrive_phase3_timeWait_stale_taken mem laws config key now b rel target
          state notDue notTimeout unicast farRto stale offerRead hR hRows hNb hDue)
      (fun zero => arrive_phase3_timeWait_noRoom_taken mem laws config key now b rel target
          state notDue notTimeout unicast farRto zero room offerRead hR hRows hNb hDue)
      (fun can => TcpLayerTopCloseArriveReopen.arrive_phase3_reopen_taken mem laws config key now b
          rel target state notDue notTimeout farRto offerRead hR hRows hNb hDue can)
  · exact ordinary (fun decoded seg input =>
      TcpLayerTopCloseArriveReopen.reopenTwScope_false_of_rst row seg (rst decoded seg input))

/-- The `time_wait_no_room` input of `TcpLayerTopCloseArrivalRoute.CloseArrivalInputs`
(hole `twNoRoom` of `TcpLayerTopAssemblyDischarges.closeInputs_live`): a selected live
TIME-WAIT row, its deadline not reached, room in the reset ring, and a fresh SYN that
leaves no send room. The native group discard is `arrive_close_transport`'s; the user
timeout is off in TIME-WAIT (`idle_deadlines_exact`), the retransmission timer is clear
(`tw_retransmit_clear`) and the Timestamps offer follows the log (`settings_reads`). -/
theorem time_wait_no_room {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (phase : IsPhase3Arrival mem s b) :
    ∀ i row hasFin,
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → ¬ TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now →
      s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) →
      (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
        TcpLayerTopCloseArriveSpec.canReopenTw row seg = true ∧
        TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0) →
      ArriveObl mem laws config key s l h now b := by
  intro i row hasFin selected state due room noRoom
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel phase (fun unicast => ?_)
  obtain ⟨_, _, _, _, notBefore, _, active⟩ := selected.active
  have timeout : row.user_timeout_at = seq.FAR := by
    have deadlines := notBefore.idle_deadlines_exact i row active.1
    have off : userTimeoutDeadline row = seq.FAR.val := by
      unfold userTimeoutDeadline
      simp [state]
    cases idle : row.idle
    · exact (deadlines.2.2.1 idle).2.1
    · exact UScalar.eq_of_val_eq ((deadlines.2.2.2.1 idle).2.trans off)
  exact arrive_phase3_timeWait_noRoom mem laws config key now b rel selected.target state
    (Bool.eq_false_of_not_eq_true due)
    (by rw [timeout]; exact fun expired => Nat.lt_irrefl _ expired.1)
    unicast (active.2.2.2.tw_retransmit_clear state) noRoom room
    (fun _ _ act => act.2.2.2.settings_reads.1)

#print axioms arrive_phase3_timeWait_noRoom

/-- A selected live TIME-WAIT arrival before its deadline, at a named witness `cs`
(`TcpLayerTopCloseArriveReopen.timeWait_reopen_cases`): an ordinary segment
(`arrive_phase3_timeWait_taken`), a stale SYN (`arrive_phase3_timeWait_stale_taken`), a
fresh SYN with no send room with the reset ring full (`arrive_phase3_timeWait_reset_full`)
or not (`arrive_phase3_timeWait_noRoom_taken`), and a reopen
(`arrive_phase3_reopen_taken`). Each exit carries the records step from `cs`. -/
theorem arrive_phase3_timeWait_live_records {M Bf Rn Rw Ow : Type}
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
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l)
    (hchal_cs : ∀ inc, ActiveRowInc mem laws s cs l i row inc →
        row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
        row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
        row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
          (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val)
    (hopen_all : ∀ cs inc (c' : conn.Conn Bf Rn) (x : Rx) (now1 : U64),
      ActiveRowInc mem laws s cs l i row inc → TwStayRel row c' now1 inc x → TwStayOpen row c' inc x) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now b :=
  TcpLayerTopCloseArriveReopen.timeWait_reopen_cases htarg
    (fun ordinary => (arrive_phase3_timeWait_taken mem laws config key now b hrel htarg htw hnot_tw
      hnot_ut unicast farRto offerRead hR hRows hNb hDue hchal_cs ordinary
      hopen_all).toArriveOblRecords)
    (fun stale => (arrive_phase3_timeWait_stale_taken mem laws config key now b hrel htarg htw
      hnot_tw hnot_ut unicast farRto stale offerRead hR hRows hNb hDue).toArriveOblRecords)
    (fun zero => by
      by_cases full : s.owed_len = Slice.len ((owedLaw laws).view s.owed)
      · exact arrive_phase3_timeWait_reset_full mem laws config key now b hrel htarg htw hnot_tw
          hnot_ut unicast farRto zero full prepare hR hRows hNb hDue
      · exact (arrive_phase3_timeWait_noRoom_taken mem laws config key now b hrel htarg htw hnot_tw
          hnot_ut unicast farRto zero full offerRead hR hRows hNb hDue).toArriveOblRecords)
    (fun can => (TcpLayerTopCloseArriveReopen.arrive_phase3_reopen_taken mem laws config key now b
      hrel htarg htw hnot_tw hnot_ut farRto offerRead hR hRows hNb hDue can).toArriveOblRecords)

#print axioms arrive_phase3_timeWait_live_records
#print axioms time_wait_no_room

end top

end TcpLayerTopCloseArriveTwNoRoom
