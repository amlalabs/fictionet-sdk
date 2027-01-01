import TcpLayer.Effect.Arrive.OpenTimerStep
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Acks
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.Recv.Host
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.PacedChallenge
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.ProcRxReactBurstOk
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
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
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGo

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible crossingAckCompatible_of_settled
  validTraceUntimed_snoc_process_open_compatible crossing_settlement_options)

section SliceTrace

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
private theorem entry_time_le_proj {tr : List (Entry Msg)} {t : Nat}
    (ht : ∀ e ∈ tr, e.time ≤ t) : ∀ ev ∈ proj tr, ev.time ≤ t :=
  TcpLayerTopHandshakeReclaim.entry_time_le_of_proj ht

/-- The actual receive and optional urgent report satisfy the endpoint rules
when the arrival acknowledges no new octet. The urgent evidence identifies
the report queued by the receive stage. -/
theorem go_slice_trace_urgent (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) 
    (hcompat : CrossingAckCompatible inc.agreed inc.proto x)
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
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) :
    EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnla : lastAck inc.agreed inc.proto = false := by
    have h := (hm.state_sync hft).2.2.1
    rcases hest with e | e | e <;> rw [e] at h <;> exact h
  have hV := validTraceUntimed_snoc_process_open_compatible htr.2.2.2.2.1
    hm.not_ended hm.not_awaiting_rst hm.not_pending_abort
    (fun h => by change lastAck inc.agreed inc.proto = true at h; rw [hnla] at h; cases h)
    env.time_wait hports rfl
    (fun last hl => entry_time_le_proj htime last (List.mem_of_getLast? hl)) hsyn hcompat hrecv
  have huna := sndState_una_snoc_rx_at_una inc.agreed inc.proto x hnoadv
  have hnoy : ∀ y, outstanding (sndState inc.agreed inc.proto) y = true →
      lt32 y (sndState inc.agreed (inc.proto ++ [Event.received x])).una = true → False := by
    intro y hout hlt
    rw [huna, not_lt32_una_of_outstanding lwB lwE env y hout] at hlt
    cases hlt
  have hburst := TcpLayerTopDataProcBurst.proc_rx_react_burst_ok (optRtt := none) (optUrg := optUrg)
    (optCong := none) (emitCwndRed := false) htr (by exact_flag hm.no_pending_obl) hact (fun _ => hsyn)
    (fun h => by
      have impossible : timeWait inc.agreed inc.proto = true := h
      rw [env.time_wait] at impossible
      cases impossible)
    hchallenge hm.not_ended htime hV
    hlocal hret hm.no_abort_call
    (fun h => by
      have h2 : phase inc.agreed inc.proto = .start := h
      rw [env.phase] at h2; cases h2)
    (fun _ _ _ hi _ _ ⟨y, _, hout, hlt⟩ => (hnoy y (by have h := hout _ hi (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h) hlt).elim)
    (fun _ _ _ _ _ _ _ _ _ _ hi _ _ ⟨y, _, hout, hlt⟩ => (hnoy y (by have h := hout _ hi (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h) hlt).elim)
    (fun _ h => by cases h) hurg_ok (fun _ h => by cases h) (fun h => by cases h)
    hurg_new ?_ (fun _ _ _ _ _ _ _ _ ⟨y, _, hout, hlt⟩ => (hnoy y hout hlt).elim)
  · simpa [TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd] using hburst
  · intro h
    unfold repairs at h
    have han : acksNew inc.agreed inc.proto x = false := by
      unfold acksNew; rw [huna]; exact TcpProtoSpec.SendStream.lt32_self _
    split at h
    · simp only [Bool.and_eq_true] at h
      exact absurd h.2 (by rw [show proj (entries inc.log) = inc.proto from rfl, han]; decide)
    · cases h

/-- The endpoint log of the slice's record after the arrival, when SEG.ACK
does not advance SND.UNA (SEG.ACK = SND.UNA or an old ACK: no octet newly acknowledged, so no RTT sample, congestion step or
loss reaction is owed) and the segment carries no URG: the record's last log
with `.received x m` appended meets the untimed endpoint rules and has no
pending endpoint obligation. The decision's `RecvOk` is `go_slice_recv`'s;
`hports`, `hlocal` and `hret` are what the take path furnishes about the
arrival's ports, the local address and IP options. -/
theorem go_slice_trace (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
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
    (hurg : x.seg.header.flags.urg = false)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) :
    EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ [Entry.received x m]) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ [Entry.received x m]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have h := go_slice_trace_urgent (optUrg := none) rb key net lwB lwE env hm (Or.inl hest)
    (crossingAckCompatible_of_iss_lt env hm (Or.inl hest) hiu) htr
    hrecv hact hsyn hchallenge (fun n hn => by cases hn) (by
      intro _ _ uOff hu
      simp [rxUrgentOffset, rxUrgent, hurg] at hu) hnoadv hports htime hlocal hret
  simpa [TcpLayerTopDataProcBurst.optEntry] using h

#print axioms go_slice_trace_urgent

/-- The host reads the receive and the same optional urgent report whose
endpoint evidence justifies the reaction burst. -/
theorem go_slice_reads_urgent (rb : Nat → Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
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
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair)) :
    let rest : List (CallsEv Msg) := match optUrg with
      | none => []
      | some n => [.queueReport nm x.t (.urgent n)]
    let es : List (Entry Msg) := TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: rest))
      (Function.update cs nm
        (init ++ [TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es)])) (tcpCookieTags cookieKey) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  dsimp only
  let rest : List (CallsEv Msg) := match optUrg with
    | none => []
    | some n => [.queueReport nm x.t (.urgent n)]
  let es : List (Entry Msg) := TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
  have hmem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc hmem
  have htr' := go_slice_trace_urgent (rb nm) key net lwB lwE env hm (Or.inl hest)
    (crossingAckCompatible_of_iss_lt env hm (Or.inl hest) hiu) htr hrecv hact hsyn hchallenge hurg_ok hurg_new hnoadv
    hports htime hlocal hret
  have hes : ∀ e ∈ es, TcpLayerTopDataGeneralGoReads.ReactEntry e ∧ e.time = x.t := by
    cases optUrg with
    | none => simp [es]
    | some n =>
      intro e he
      simp only [es, TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at he
      subst e
      exact ⟨Or.inr (Or.inl ⟨x.t, .urgent n, rfl⟩), rfl⟩
  have hrest : toHostLog rest =
      es.map fun e => HostEv.conn nm (TcpLayerTopDataGeneralGoReads.reactTag e) := by
    cases optUrg <;>
      simp [rest, es, toHostLog,
        TcpLayerTopDataGeneralGoReads.reactTag]
  have h := TcpLayerTopDataGeneralGoReads.hostReads_proc_burst (rest := rest) (es := es) hR
    hm.in_names hcs hm.not_ended (by rw [env.phase]; intro hh; cases hh) htimeH hact
    hes hrest hfits hdispatch complete
    (fun n hn => by rw [hnet] at hn; obtain rfl := Option.some.inj hn; exact htr'.1)
  refine ⟨?_, htr'.2⟩
  cases optUrg <;> simpa only [rest, es] using h

/-- `ProcOut.reads` for the slice with SEG.ACK at or below SND.UNA and no URG: the
host still reads its events after `procEv nm inc.pair x m` with no
reaction, the record's last log becoming `procInc inc [.received x m]`.
`hnet` ties the decision's network to the record's pair, `hfits` and
`hdispatch` are the take path's demultiplexing of the arrival to this TCB,
and `htimeH` bounds the host log's times by the arrival's. -/
theorem go_slice_reads (rb : Nat → Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {x : Rx} {m : RecvMore}
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf (rb nm) deviceMtu key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (rb nm) deviceMtu key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg : x.seg.header.flags.urg = false)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair)) :
    HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [procEv nm inc.pair x m]))
      (Function.update cs nm (init ++ [TcpLayerTopDataGeneralGoLog.procInc inc [Entry.received x m]])) (tcpCookieTags cookieKey) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [Entry.received x m]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have h := go_slice_reads_urgent (optUrg := none) rb key net lwB lwE hR complete hcs env hm hest hiu
    hnet hrecv hact hsyn hchallenge (fun n hn => by cases hn) (by
      intro _ _ uOff hu
      simp [rxUrgentOffset, rxUrgent, hurg] at hu) hnoadv hports htimeH hlocal hret hfits hdispatch
  simpa [TcpLayerTopDataProcBurst.optEntry] using h

#print axioms go_slice_reads_urgent

end SliceTrace

section SliceOut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv

open TcpLayerTopDataGeneralGoLog (procInc)

open TcpLayerSackInv (boardOf)

open TcpLayerTopDataRunsMem (boardSeqs)

/-! ## `GoStep`'s conclusion on the slice, but for `ProcRowOk` and the ACK deadlines -/

variable {M Bf Rn Rw Ow : Type}

/-- The actual receive stages and final row determine the optional urgent
report in both the host log and the endpoint log. This composes the existing
receive certificate with its text report and host-reading certificates. -/
theorem goStep_slice_urgent_reads {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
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
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does traffic not carry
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
        sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair)) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n));
      let rest : List (CallsEv Msg) := match optUrg with
        | none => []
        | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)];
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto x ∧
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l') (Function.update cs (slotRecordId at_ c) (init ++ [inc'])) (tcpCookieTags cookieKey) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) ∧
      (optUrg = none → c'.reports = c.reports ∧
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → UrgentSet c.reports c'.reports n) ∧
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
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsui := (hRows.syn_una_iss_sync at_ c hslot hft).2
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest
      hrfin hnoKept hfin0 hverd hce_back hbytes hdata samp hsamp
  have hearly : c'.early = c6.early := by
    by_cases h6c : c6.state = .Closed
    · rw [hcl h6c]
    · obtain ⟨u, -, hu⟩ := hncl h6c; rw [hu]
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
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
    go_slice_text_urgent (bufLaw laws) (runsLaw laws) (c' := c') env hmatch0 (Or.inl hest) hrfin hk
      (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open hx.2.2.2.2.2) hseg hurgp rfl (phase_synchronized_of_established hx.2.2.2.2.1) rfl
      (fun h => by obtain ⟨u, -, hu⟩ := hncl h; rw [hu])
  obtain ⟨hreads, hnp⟩ := go_slice_reads_urgent config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) hR hRows.handOffs_complete hcs_nm env hmatch0 hest hiu hnet hrecvx rfl hsyn
    (TcpLayerPacedLog.challenge_process (hmatch0.invalid_ack_sync hft) env.clock_far rfl _ _) hurg_ok hurg_new (by rw [env.snd_una]; exact hnoadv)
    (hports _) htimeH hlocal hret hfits hdispatch
  refine ⟨hrecvx, ?_, ?_, hnone, hsome, hur, hlo, hsignal, hx.2.2.2.2.2, hncl⟩
  · cases optUrg <;> simpa only [es, rest] using hreads
  · rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact (by exact_flag hnp)

#print axioms goStep_slice_urgent_reads

end SliceOut

section SliceUrgentOut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv

open TcpLayerTopDataGeneralGoLog (procInc)

open TcpLayerSackInv (boardOf)

open TcpLayerTopDataRunsMem (boardSeqs)

variable {M Bf Rn Rw Ow : Type}

/-- The actual optional urgent report satisfies the host's processed-row
contract once the ordinary post-row invariant is established. -/
theorem goStep_slice_urgent {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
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
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does traffic not carry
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
        sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (hfresh : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (hkeep : c'.agreed.stamps = .Off → c.karn.active = true → c'.karn.active = true) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n));
      let rest : List (CallsEv Msg) := match optUrg with
        | none => []
        | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)];
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) ∧
      (ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
        ProcOut mem laws config key cookieKey deviceMtu s' cs l
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
          at_ c c' init inc x m rest inc' optUrg) := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  obtain ⟨c5, c6, h6, hk, hearly, hread⟩ := goStep_slice_urgent_reads
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hrfin hnoKept hfin0 hverd hurgp hnoadv hce_back hbytes hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  obtain ⟨hrecvx, hreads, hnp, hnone, hsome, _, _, _, hpost, htail⟩ := hread
  have hst6 : c6.state = .Established := by rw [hpost.1]; exact (hk.2.2.2.1.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest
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
    have postmask := takepost.deferred
    dsimp only at postmask
    rw [hfinal]
    exact postmask.trans hk.2.2.2.2.2.2.2.2.2.1
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have proto : inc'.proto = inc.proto ++ [.received x] := by
    rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto]
    have erased : ∀ o : Option Nat, proj (TcpLayerTopDataProcBurst.optEntry o
        (fun n => Entry.report (Message := Msg) x.t (.urgent n))) = [] := by
      intro o; cases o <;> rfl
    rw [erased, List.append_nil]
  refine ⟨hrecvx, hnp, fun hok est => ?_⟩
  refine
    { time := hnow
      taken := by rfl
      rest_internal := ?_
      rest_reports := ?_
      rest_urgent := ?_
      reads := hreads
      carried := rfl
      syns := ?_
      acks := by
        have ha := go_slice_acks_urgent (x := x) (m := m) (optUrg := optUrg)
          hrel hR hRows hcs_nm hmatch0 hnow hfresh
        cases hopt : optUrg <;> simpa only [es, rest, inc', hopt] using ha
      gen := gen
      ends := ends
      not_closed := by rw [state]; intro h; cases h
      not_listen := by rw [state]; intro h; cases h
      now_eq := by rw [clk]; exact hnow
      timer := (TcpEffect.arrive_open_general_with_timer hrun env.syn_una (hRows.slot_wf at_ c hslot).sack_board).at_now
      deferred := defbit
      reports_none := fun hn => (hnone hn).2
      reports_some := hsome
      advice := adv
      ok := hok
      agreed := fun _ => rfl
      takesFirst := fun none_ => by
        have seen := TcpLayerTopDataGeneralGo.peerSyn_of_row (by rw [hest]; trivial) (by rw [hest]; nofun) hmatch0
        rw [none_] at seen; cases seen
      burst := burst_of_procInc inc x m (reactEntry_optUrgent optUrg x.t)
      rto_est := est
      karn_settle := TcpLayerTopDataGeneralGo.karn_settle_of_keep hkeep
      loss_una := TcpLayerTopDataGeneralGo.loss_una_of_procInc (fun _ _ h => by
        change _ ∈ TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) at h
        cases hopt : optUrg <;> simp [hopt, TcpLayerTopDataProcBurst.optEntry] at h) }
  · intro e he
    cases hopt : optUrg with
    | none => simp [rest, hopt] at he
    | some n =>
      simp only [rest, hopt, List.mem_singleton] at he
      subst e
      exact Or.inr (Or.inl ⟨.urgent n, rfl⟩)
  · intro e he r hr
    cases hopt : optUrg with
    | none => simp [rest, hopt] at he
    | some n =>
      simp only [rest, hopt, List.mem_singleton] at he
      subst e
      cases he
      exact ⟨n, rfl, rfl⟩
  · intro n hn
    cases hopt : optUrg with
    | none => rw [hopt] at hn; cases hn
    | some k =>
      rw [hopt] at hn
      obtain rfl := Option.some.inj hn
      simp [rest, hopt]
  · rw [proto]
    exact TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet _ _
      (fun e he => by
        rw [List.mem_singleton] at he; subst he
        exact ⟨rfl, fun r hr => by cases hr; exact hsyn⟩)
      (hRows.all_syns_ws _ hmatch0.in_names inc hmem)

#print axioms goStep_slice_urgent

end SliceUrgentOut
end TcpLayerTopDataGeneralGo
