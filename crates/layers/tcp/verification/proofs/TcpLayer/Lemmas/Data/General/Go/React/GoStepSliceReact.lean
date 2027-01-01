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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceKeepsNoFin
import TcpLayer.Lemmas.Data.General.Go.Recv.Host
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.GoStepSliceUrgent
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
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
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReact

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoReads (reactTag)

section SliceReads

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoLog (procInc)

/-- `go_slice_reads_urgent` with the reaction entries `rs` after the optional
urgent report: the host reads the receive, the report and one `reactCall` per
reaction, the record's last log becoming
`procInc inc (.received x m :: (ur ++ rs))`, given that the reaction is
justified after the receive and the report (`hstep`). -/
theorem go_slice_reads_react (rb : Nat → Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {optUrg : Option Nat} {rs : List (Entry Msg)}
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hcompat : TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto x)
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
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (hstep : ReactionStep deviceMtu (rb nm) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) rs) :
    let ur : List (CallsEv Msg) := match optUrg with
      | none => []
      | some n => [.queueReport nm x.t (.urgent n)]
    let es : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ rs
    HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: (ur ++ rs.map (reactCall nm))))
      (Function.update cs nm (init ++ [procInc inc (Entry.received x m :: es)])) (tcpCookieTags cookieKey) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  dsimp only
  let ur : List (CallsEv Msg) := match optUrg with
    | none => []
    | some n => [.queueReport nm x.t (.urgent n)]
  let uEs : List (Entry Msg) :=
    TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
  have hmem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc hmem
  have htr' := go_slice_trace_urgent (rb nm) key net lwB lwE env hm hest hcompat htr hrecv hact hsyn hchallenge
    hurg_ok hurg_new hnoadv hports htime hlocal hret
  have hsplit : entries inc.log ++ Entry.received x m :: (uEs ++ rs) =
      (entries inc.log ++ Entry.received x m :: uEs) ++ rs := by simp
  obtain ⟨hT, hN⟩ := hstep htr'.1 htr'.2
  rw [← hsplit] at hT hN
  have hes : ∀ e ∈ uEs ++ rs, TcpLayerTopDataGeneralGoReads.ReactEntry e ∧ e.time = x.t := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · cases optUrg with
      | none => simp [uEs] at he
      | some n =>
        simp only [uEs, TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at he
        subst e
        exact ⟨Or.inr (Or.inl ⟨x.t, .urgent n, rfl⟩), rfl⟩
    · exact ⟨reaction_reactEntry (hrs e he).1, (hrs e he).2⟩
  have hrest : toHostLog (ur ++ rs.map (reactCall nm)) =
      (uEs ++ rs).map fun e => HostEv.conn nm (reactTag e) := by
    rw [toHostLog_append, toHostLog_reactCalls, List.map_append]
    congr 1
    cases optUrg <;> simp [ur, uEs, toHostLog, reactTag]
  have h := TcpLayerTopDataGeneralGoReads.hostReads_proc_burst
    (rest := ur ++ rs.map (reactCall nm)) (es := uEs ++ rs) hR
    hm.in_names hcs hm.not_ended (by rw [env.phase]; intro hh; cases hh) htimeH hact
    hes hrest hfits hdispatch complete
    (fun n hn => by rw [hnet] at hn; obtain rfl := Option.some.inj hn; exact hT)
  refine ⟨?_, (by exact_flag hN)⟩
  cases optUrg <;> simpa only [ur, uEs] using h

#print axioms go_slice_reads_react

end SliceReads

section SliceOut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

variable {M Bf Rn Rw Ow : Type}

/-- `goStep_slice_urgent_reads` with the reaction entries `rs` after the
optional urgent report: the record's new last log is
`procInc inc (.received x m :: (ur ++ rs))` and the host's events after
`procEv` are the report's and `rs.map (reactCall nm)`. `hrs`: each entry of
`rs` is a reaction at the call's clock; `hstep`: the reaction is justified
after the receive and any urgent prefix. -/
theorem goStep_slice_react_reads {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed (ownConfig cfgOf (slotRecordId at_ c)) secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does traffic not carry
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
        sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    -- the reaction after the receive
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs)
    -- the crossed handshake's settlement (`crossingAckCompatible_of_iss_lt` past our SYN,
    -- `crossingAckCompatible_of_row` at SND.UNA = ISS)
    (hcompat : ∀ y : Rx, TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto y) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧ keptPeerFin c' = keptPeerFin c6 ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ rs;
      let rest : List (CallsEv Msg) := (match optUrg with
        | none => []
        | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)]) ++
        rs.map (reactCall (slotRecordId at_ c));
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
      TcpLayerTopDataGeneralGo.TextStageFrame (bufLaw laws) (runsLaw laws) c5 c6 ∧
      c' = { c6 with
        incarnation.ack_owed := c'.incarnation.ack_owed
        incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
        owes := c'.owes } := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1
      hrfin hgeometry history hfin hverd hce_back hbytes hdata samp hsamp
  have hframe := TcpLayerTopDataGeneralGo.tail_any_frame hcl hncl
  have hearly : c'.early = c6.early := by rw [hframe]
  have hkept : keptPeerFin c' = keptPeerFin c6 := by rw [hframe]; rfl
  refine ⟨c5, c6, h6, hk, hearly, hkept, ?_⟩
  intro x optUrg es rest inc' l'
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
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
    go_slice_text_urgent (bufLaw laws) (runsLaw laws) env hmatch0 hest hrfin hk
      hx.2.2.2.2.2.2.1 hseg hurgp rfl (TcpLayerTopDataGeneralGoTextOpen.phase_after_of_takesText hmatch0 hest env.peer_syn x) rfl (fun _ => hframe)
  obtain ⟨hreads, hnp⟩ := go_slice_reads_react config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hRows.handOffs_complete hcs_nm env hmatch0 hest (hcompat _)
    hnet hrecvx rfl hsyn
    (TcpLayerPacedLog.challenge_process (hmatch0.invalid_ack_sync hft) env.clock_far rfl _ _) hurg_ok hurg_new (by rw [env.snd_una]; exact hnoadv)
    (hports _) htimeH hlocal hret hfits hdispatch hrs (hstep _ optUrg)
  refine ⟨hrecvx, ?_, ?_, hnone, hsome, hur, hlo, hsignal, hx.2.2.2.2.2.2.2, hframe⟩
  · cases optUrg <;> simpa only [es, rest] using hreads
  · rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact (by exact_flag hnp)

#print axioms goStep_slice_react_reads

/-- `goStep_slice_urgent` with the reaction entries `rs` after the optional
urgent report: the run's row `c'` with the record's new last log
`procInc inc (.received x m :: (ur ++ rs))` and the host events
`procEv :: (urgent report ++ rs.map reactCall)` meets every clause of
`ProcOut` given the row's `ProcRowOk`. `hrs` and `hstep` as in
`goStep_slice_react_reads`. -/
theorem goStep_slice_react {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed (ownConfig cfgOf (slotRecordId at_ c)) secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does traffic not carry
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
    -- the reaction after the receive
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs)
    -- the crossed handshake's settlement (`crossingAckCompatible_of_iss_lt` past our SYN,
    -- `crossingAckCompatible_of_row` at SND.UNA = ISS)
    (hcompat : ∀ y : Rx, TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto y)
    (hsettle : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      ∃ e ∈ rs, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y))
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧ keptPeerFin c' = keptPeerFin c6 ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ rs;
      let rest : List (CallsEv Msg) := (match optUrg with
        | none => []
        | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)]) ++
        rs.map (reactCall (slotRecordId at_ c));
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) ∧
      (ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
        ProcOut mem laws config key cookieKey deviceMtu s' cs l
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
          at_ c c' init inc x m rest inc' optUrg) := by
  obtain ⟨c5, c6, h6, hk, hearly, hkept, hread⟩ := goStep_slice_react_reads (hcompat := hcompat)
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hkf1 hrfin hgeometry history hfin hverd hurgp hnoadv hce_back hbytes hdata hnet m hlocal hret samp
    hsamp hports hfits hdispatch rs hrs hstep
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
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hrsx : ∀ e ∈ rs, Reaction e ∧ e.time = x.t := hrs
  have proto : inc'.proto = inc.proto ++ Event.received x :: proj rs := by
    rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto, TcpProtoSpec.SendStream.proj_append,
      urgent_proj]
    simp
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
  have hmapRest : ∀ e ∈ rs.map (reactCall (slotRecordId at_ c)),
      ∃ en, Reaction en ∧ en.time = x.t ∧ e = reactCall (slotRecordId at_ c) en := by
    intro e he
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
    exact ⟨en, (hrsx en hen).1, (hrsx en hen).2, rfl⟩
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
      acks := go_slice_acks_react (x := x) (m := m) (optUrg := optUrg) rest hrsx
          hrel hR hRows hcs_nm hmatch0 hnow hfresh
      gen := gen
      ends := ends
      not_closed := (state.takesText hest).ne_closed
      not_listen := (state.takesText hest).ne_listen
      now_eq := by rw [clk]; exact hnow
      timer := (TcpEffect.arrive_open_general_with_timer hrun env.syn_una (hRows.slot_wf at_ c hslot).sack_board).at_now
      deferred := defbit
      reports_none := fun hn => (hnone hn).2
      reports_some := hsome
      advice := adv
      ok := hok
      agreed := fun _ => rfl
      takesFirst := fun none_ => by
        have seen := TcpLayerTopDataGeneralGo.peerSyn_of_row
          (TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest)
          (by rcases hest with e | e | e <;> rw [e] <;> nofun) hmatch0
        rw [none_] at seen; cases seen
      burst := TcpLayerTopDataGeneralGo.burst_of_procInc inc x m
        (reactEntry_urgent_react optUrg x.t fun e he => (hrsx e he).1)
      rto_est := est
      karn_settle := fun off cleared act _ _ => TcpLayerTopDataGeneralGo.karn_settle_of_procInc (by
        obtain ⟨e, he, hsettled⟩ := hsettle off cleared act
        exact ⟨e, List.mem_append_right _ he, hsettled⟩)
      loss_una := TcpLayerTopDataGeneralGo.loss_una_of_procInc (fun t y h => by
        rcases List.mem_append.mp h with h | h
        · exfalso
          change _ ∈ TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) at h
          cases hopt : optUrg <;> simp [hopt, TcpLayerTopDataProcBurst.optEntry] at h
        · exact hloss t y h) }
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨n, -, rfl⟩ := hurRest e he
      exact Or.inr (Or.inl ⟨.urgent n, rfl⟩)
    · obtain ⟨en, hen, ht, rfl⟩ := hmapRest e he
      exact reactCall_internal hen ht
  · intro e he r hr
    rcases List.mem_append.mp he with he | he
    · obtain ⟨n, hn, rfl⟩ := hurRest e he
      cases hr
      exact ⟨n, hn, rfl⟩
    · obtain ⟨en, -, -, rfl⟩ := hmapRest e he
      exact absurd hr reactCall_not_report
  · intro n hn
    have hmapf : (rs.map (reactCall (slotRecordId at_ c))).filter
        (fun e => match e with | .queueReport .. => true | _ => false) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      obtain ⟨en, -, -, rfl⟩ := hmapRest e he
      simp [reactCall]
    simp only [rest, List.filter_append, hmapf, List.append_nil]
    cases hopt : optUrg with
    | none => rw [hopt] at hn; cases hn
    | some k =>
      rw [hopt] at hn
      obtain rfl := Option.some.inj hn
      simp [reactCall]
  · rw [proto]
    exact TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet _ _
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨rfl, fun r hr => by cases hr; exact hsyn⟩
        · obtain ⟨⟨t', rfl⟩, -⟩ := proj_reactions hrsx e he
          exact ⟨rfl, fun r hr => by cases hr⟩)
      (hRows.all_syns_ws _ hmatch0.in_names inc hmem)

#print axioms goStep_slice_react

end SliceOut
end TcpLayerTopDataGeneralGoReact
