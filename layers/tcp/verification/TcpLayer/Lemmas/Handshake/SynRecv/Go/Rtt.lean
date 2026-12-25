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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoKeep
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoSentBefore
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Lemmas.Frame.ButKarn

/-! # The RTO state of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoRtt`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
RFC 6298 section 5.7: "If the timer expires awaiting the ACK of a SYN segment
and the TCP implementation is using an RTO less than 3 seconds, the RTO MUST
be re-initialized to 3 seconds when data transmission begins (i.e., after the
three-way handshake completes)." Sections 2 and 3: the first RTT sample, taken
from the ACK of our SYN,ACK when it is not retransmitted (Karn) or from the
echoed timestamp.

The native ACK of our SYN (SND.UNA = ISS) first ends the handshake's RTT state
(`begin_data`: 3 s after a SYN timeout, no SYN timeout any more), then observes
the ACK's sample, if any, on that row (`AckRttObservation`,
`TcpLayerTopCloseArriveAckSyncSpec.accept_ack_syn_observation_spec`, through
`TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_tail_rows`). The log's
`rtoAfter` does the same: the processed arrival that establishes the
connection drops a SYN-timeout RTO to 3 s
(`TcpLayerTopHandshakeSynSentEstFields.rtoAfter_snoc_establish`), and the
reaction's RTT entry measures.

* `establishing_ack_rto_sync`: `RowMatchesInc.rto_sync` and the estimator
  containment after an arrival that establishes the connection, the run's own
  sample (`optRtt`, none when the native run selects none), and reaction
  entries without a sample, from the old row's `rto_sync` and containment.
* `synRecv_go_rto_sync`: the same for the processed SYN-RECEIVED row. The
  record's new last log is `procInc inc (.received x m :: (optEntry optRtt
  (.rtt t) ++ es2))`, and `optRtt` is the sample `ackRttSample` selects on the
  old row (`w_rtt_native`, as `TcpLayerTopCloseArriveClosingGoTiming` takes it).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopFrame (Fld)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopCloseArriveAckSpec (ackRttSample AckRttObservation)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoRtt

section Rtt

variable {B E : Type}

/-- The sample `ackRttSample` selects and the timestamp `tx_tsval` sends read only the
clock, the Karn marker, the Agreed and the timestamp offset. -/
theorem ackRttSample_congr (stamps : Option (U32 × U32)) (ack : U64) (tv : U32)
    {c d : conn.Conn B E} (hnow : d.now = c.now)
    (hkarn : d.incarnation.karn = c.incarnation.karn)
    (hagr : d.incarnation.agreed = c.incarnation.agreed) :
    ackRttSample d stamps ack tv = ackRttSample c stamps ack tv := by
  unfold ackRttSample
  rw [hnow, hkarn, hagr]

theorem tx_tsval_congr (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c d : conn.Conn B E} (hnow : d.now = c.now)
    (hoff : d.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) :
    conn.Conn.tx_tsval iR iM eR eM d = conn.Conn.tx_tsval iR iM eR eM c := by
  simp only [conn.Conn.tx_tsval_eq]
  rw [hnow, hoff]

#print axioms ackRttSample_congr
#print axioms tx_tsval_congr

open TcpLayerTopDataProcBurstObs TcpLayerTopDataGeneralGoAdvRtt in
/-- **`RowMatchesInc.rto_sync` and the estimator containment after an arrival that
establishes the connection.** The old log is not established and the arrival `x`
establishes it; the native row ended the handshake's RTT state (`began`, RFC 6298
section 5.7) on the row `xr` and then observed the ACK's sample on it
(`observation`); `optRtt` is that sample's duration (`native`), logged first in the
reaction, and the further reaction entries `es2` carry no sample. -/
theorem establishing_ack_rto_sync
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c xr row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {stamps : Option (U32 × U32)} {ack : U64} {tv : U32}
    {valid : (RttProofs.config xr.rtt_config).Valid}
    (matched : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (beforeOpen : established inc.agreed inc.proto = false)
    (afterEstablished : established inc.agreed (inc.proto ++ [.received x]) = true)
    (reaction : ∀ e ∈ es2, ReactEntry e) (noSamples : ∀ e ∈ es2, e.isRtt = false)
    (began : fictionet_core.rtt.Tcp.begin_data c.rtt = ok xr.rtt)
    (sameConfig : xr.rtt_config = c.rtt_config)
    (observation : AckRttObservation iR iM eR eM xr stamps ack row.rtt valid)
    (tsval : conn.Conn.tx_tsval iR iM eR eM xr = ok tv)
    (native : optRtt = (ackRttSample xr stamps ack tv).map
      fun s => s.acknowledged_at.val - s.sent_at.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate) :
    Fld.holds deviceMtu lwB lwE l' nm' row
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) .rto_sync ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  obtain ⟨hrto0, hss0, whole0⟩ := matched.rto_sync four
  -- the RTO state after the establishing arrival (RFC 6298 section 5.7)
  obtain ⟨r1, r2, r3⟩ :=
    TcpLayerTopHandshakeSynSentEstFields.rtoAfter_snoc_establish tcpEndpointConfig.rto inc.agreed
      (entries inc.log) x m beforeOpen afterEstablished
  -- the native estimator after `begin_data`
  obtain ⟨d, hd1, hdv⟩ :=
    TcpLayerAcceptable.ok_of_spec (RttProofs.tcp_begin_data_spec c.incarnation.rtt)
  rw [show fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok xr.incarnation.rtt
    from began] at hd1
  obtain rfl := TcpLayerArrive.ok_inj hd1
  have hdrto : (RttProofs.tcp xr.rtt).rto =
      (if c.incarnation.rtt.short_syn_timeout then 3000 else c.incarnation.rtt.rto.val) :=
    (congrArg (fun s => s.rto) hdv).trans rfl
  have hdss : (RttProofs.tcp xr.rtt).shortSynTimeout = false :=
    (congrArg (fun s => s.shortSynTimeout) hdv).trans rfl
  have hdest : (RttProofs.tcp xr.rtt).estimate = (RttProofs.tcp c.incarnation.rtt).estimate :=
    (congrArg (fun s => s.estimate) hdv).trans rfl
  let received := entries inc.log ++ [Entry.received x m]
  have establishedReceived : established inc.agreed (proj received) = true := by
    rw [show proj received = inc.proto ++ [.received x] from
      TcpLayerTopDataRfcRx.proj_snoc_received (entries inc.log) x m]
    exact afterEstablished
  have r1' : (rtoAfter tcpEndpointConfig.rto inc.agreed received).rto =
      (if (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).shortSyn then 3000
        else (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto) := r1
  have r2' : (rtoAfter tcpEndpointConfig.rto inc.agreed received).estimate =
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate := r2
  have r3' : (rtoAfter tcpEndpointConfig.rto inc.agreed received).shortSyn = false := r3
  have agreement : (procInc inc (.received x m ::
      (optEntry optRtt (Entry.rtt t) ++ es2))).agreed = inc.agreed := rfl
  cases hs : ackRttSample xr stamps ack tv with
  | none =>
    simp only [hs, Option.map] at native
    subst native
    have update : row.rtt = xr.rtt := by
      have u := observation tv tsval
      rw [hs] at u
      exact u
    have logEq : entries (procInc inc (.received x m ::
        (optEntry (none : Option Nat) (Entry.rtt t) ++ es2))).log = received ++ es2 := by
      rw [procInc_entries]
      simp [received, optEntry]
    have suffix : rtoAfter tcpEndpointConfig.rto inc.agreed (received ++ es2) =
        rtoAfter tcpEndpointConfig.rto inc.agreed received :=
      rtoAfter_append_react _ _ _ _ establishedReceived reaction noSamples
    refine ⟨?_, ?_⟩
    · dsimp only [Fld.holds]
      intro _
      rw [logEq, agreement, update]
      refine TcpLayerRtoWhole.stored_kept suffix noSamples ⟨?_, ?_, ?_⟩
      · rw [r1']
        have hd : (xr.rtt.rto.val : Rat) =
            ((if c.incarnation.rtt.short_syn_timeout then 3000 else c.incarnation.rtt.rto.val : Nat) :
              Rat) := by
          rw [← hdrto]; rfl
        show (if (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).shortSyn then
            (3000 : Rat) else (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto) ≤
          (xr.rtt.rto.val : Rat)
        rw [hd]
        have hss : c.incarnation.rtt.short_syn_timeout =
            (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).shortSyn := hss0
        rw [← hss]
        cases c.incarnation.rtt.short_syn_timeout
        · simpa using hrto0
        · simp
      · rw [r3']; exact hdss
      · refine TcpLayerRtoWhole.below_of_data r1 hrto0 whole0 ?_
        rw [← hss0]
        change (((RttProofs.tcp xr.rtt).rto : Nat) : Rat) = _
        rw [hdrto]
        change _ = if c.incarnation.rtt.short_syn_timeout then _ else _
        cases c.incarnation.rtt.short_syn_timeout <;> rfl
    · rw [logEq, agreement, suffix, update, r2', hdest]
      exact contained
  | some sample =>
    have update := observation tv tsval
    rw [hs] at native update
    simp only [Option.map_some] at native
    subst native
    let r := sample.acknowledged_at.val - sample.sent_at.val
    have horizon : (rtoAfter tcpEndpointConfig.rto inc.agreed (received ++ [.rtt t r])).rto
        ≤ (RttSpec.clockLimit : Rat) := by
      rw [rtoAfter_snoc_rtt_est _ _ _ _ _ establishedReceived]
      dsimp only
      change min (60000 : Rat) _ ≤ _
      exact le_trans (min_le_left _ _) (by decide)
    have hshort : (RttProofs.tcp xr.rtt).shortSynTimeout =
        (rtoAfter tcpEndpointConfig.rto inc.agreed received).shortSyn := by
      rw [r3']; exact hdss
    have hcont : RttSpec.Precision.ContainsEstimate (RttProofs.tcp xr.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed received).estimate := by
      rw [r2', hdest]; exact contained
    obtain ⟨estimate, short, conservative, whole⟩ := rtoAfter_snoc_rtt_observe _
      inc.agreed received t r ⟨RttProofs.config xr.rtt_config, valid⟩
      (RttProofs.tcp xr.rtt) (RttProofs.tcp row.rtt) (RttProofs.sample sample)
      establishedReceived rfl rfl (by dsimp; rw [sameConfig, config]; rfl)
      (by dsimp; rw [sameConfig, config]; rfl) (by dsimp; rw [sameConfig, config]; rfl)
      hcont hshort (ackRttSample_eligible xr stamps ack tv hs) rfl update horizon
    have sampleReact : ∀ e ∈ [Entry.rtt (Message := Msg) t r], ReactEntry e := by
      intro e he
      rw [List.mem_singleton] at he
      exact Or.inl ⟨t, r, he⟩
    have suffix : rtoAfter tcpEndpointConfig.rto inc.agreed (received ++ [.rtt t r] ++ es2) =
        rtoAfter tcpEndpointConfig.rto inc.agreed (received ++ [.rtt t r]) :=
      rtoAfter_append_react _ _ _ _
        (established_append_react _ _ _ sampleReact establishedReceived) reaction noSamples
    have logEq : entries (procInc inc (.received x m ::
        (optEntry (some r) (Entry.rtt t) ++ es2))).log = received ++ [.rtt t r] ++ es2 := by
      rw [procInc_entries]
      simp [received, optEntry]
    refine ⟨?_, ?_⟩
    · dsimp only [Fld.holds]
      intro _
      rw [logEq, agreement]
      exact TcpLayerRtoWhole.stored_kept suffix noSamples ⟨conservative, short, whole⟩
    · rw [logEq, agreement, suffix]
      exact estimate

#print axioms establishing_ack_rto_sync

open TcpLayerTopHandshakeSynRecvGoMatch in
/-- **`rto_sync` of the processed SYN-RECEIVED row and the estimator containment**
against the record's new last log `procInc inc (.received x m :: (optEntry optRtt
(.rtt t) ++ es2))`. The old log is not established (SND.UNA = ISS, the old row's
`snd_sync`) and the arrival establishes it (`synRecv_go_established`, from the
processed row's `snd_sync`, `hsnd'`); the native run ends the handshake's RTT state
and observes the ACK's sample (`synRecv_go_tail_rows`), and that sample is the one
`ackRttSample` selects on the old row (`ackRttSample_congr`, `tx_tsval_congr`),
which `w_rtt_native` logs as `optRtt`. `config` is `NotBeforeInv.rtt_min_floor`
and `contained` the old row's `RowRecovery.rto_est_sync`. -/
theorem synRecv_go_rto_sync {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss)
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the record's new last log
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat} {es2 : List (Entry Msg)}
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_native : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ∀ tv : U32,
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      optRtt = (ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (rttConfig : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (hsnd' : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  have hft : HasFourTuple c.state := by
    rw [show c.state = .SynReceived from state]; trivial
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
    hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, r_rtt, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  obtain ⟨ack, xr, valid, hlift, hadv, cfg, began, obs, xnow, xkarn, xagr, xoff⟩ := r_rtt hui
  -- the old log is not established: our SYN is not acknowledged (SND.UNA = ISS)
  have hiss_max : c.send.iss.val < c.send.max.val := by
    have := k.una_gt; have := k.una_le; have := congrArg UScalar.val k.max
    have := congrArg UScalar.val hui
    omega
  have hnest : established inc.agreed inc.proto = false := by
    have hsa := (hm.snd_sync hft hiss_max).2.2.2.1
    unfold established
    rw [hsa, hui]
    simp
  -- the receive and its reaction are reaction entries after the arrival
  have hes : ∀ e ∈ optEntry optRtt (Entry.rtt (Message := Msg) t) ++ es2, ReactEntry e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · cases optRtt with
      | none => simp [optEntry] at h
      | some r =>
        simp only [optEntry, List.mem_singleton] at h
        exact Or.inl ⟨t, r, h⟩
    · exact hes2 e h
  have hest := synRecv_go_established k hph hui hes hsnd'
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  have htvx : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst xr = ok tv := by
    rw [tx_tsval_congr _ _ _ _ xnow xoff]; exact htv
  have hnative : optRtt = (ackRttSample xr sg.stamps ack tv).map
      fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
    rw [ackRttSample_congr sg.stamps ack tv xnow xkarn xagr]
    exact w_rtt_native ack hlift hadv tv htv
  exact establishing_ack_rto_sync hm hft hnest hest hes2 hes2_rtt began cfg obs htvx hnative
    rttConfig contained

#print axioms synRecv_go_rto_sync

end Rtt

end TcpLayerTopHandshakeSynRecvGoRtt
