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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.GoStepAdvProcRowOk
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceSlotWf
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceKeepsNoFin
import TcpLayer.Lemmas.Data.General.Go.Recv.Host
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Stage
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
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Close.Spec.SlotEnds
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ProcAdvRestAwaits
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail
import TcpLayer.Lemmas.Frame.BindingKept
import TcpLayer.Lemmas.Frame.Outer.OpenGeneralKeepsBinding
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Data.General.Rx.PacedChallenge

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

section SliceOut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

variable {M Bf Rn Rw Ow : Type}

/-- `goStep_slice_react_reads` for an ACK that may advance SND.UNA (no
`hak`): the record's new last log is
`procInc inc (.received x m :: (burstEs .. ++ rs))` and the host's events
after `procEv` are `advRest`. `hreact`: the RFC justifications of the
receive's own reactions (`optRtt`, `optCong`, `emitCwndRed`); `hrs`: each
entry of `rs` is a reaction at the call's clock; `hstep`: `rs` is justified
after the receive's own reactions. -/
theorem goStep_adv_react_reads {mem : memory.Memory M Bf Rn Rw Ow}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed (ownConfig cfgOf (slotRecordId at_ c)) secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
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
    -- the receive's own reactions and their RFC justifications
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m optRtt optUrg optCong
        emitCwndRed (inc.own.any Ev.isRebuilt))
    -- further reactions after them
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m ::
          burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs)
    -- the row's `ShiftOff` (`RowReads.shift_off`): settles a crossed handshake at SND.UNA = ISS
    (hoff : TcpLayerTopRowReads.ShiftOff c) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧ keptPeerFin c' = keptPeerFin c6 ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs;
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs;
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
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hnss : c.state ≠ .SynSent := hest.ne_synSent
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun
      hest.takesText hest.kept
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
    go_slice_text_urgent (bufLaw laws) (runsLaw laws) env hmatch0 hest.takesText hrfin hk
      hx.2.2.2.2.2.2.1 hseg hurgp rfl (TcpLayerTopDataGeneralGoTextOpen.phase_after_of_takesText hmatch0 hest.takesText env.peer_syn x) rfl (fun _ => hframe)
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x :=
    TcpLayerPacedLog.challenge_process env.invalid_ack_sync env.clock_far rfl _ _
  -- the crossed handshake's options: settled on an established log; at SND.UNA = ISS read off
  -- the row (`crossing_settlement_options`)
  have hcompat : CrossingAckCompatible inc.agreed inc.proto x := by
    intro hcross hunset _
    by_cases hiu : c.send.iss.val < c.send.una.val
    · have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
      have hestL : established inc.agreed inc.proto = true := by
        unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
      have hset := (hmatch0.agreed_sync hft hnss).2.2.2.2.2 hestL hcross
      rw [hset] at hunset; cases hunset
    · exact crossing_settlement_options hRows hslot hft hnss hmatch0 (hmatch0.crossing_offers hft)
        (hoff hft hnss) hcross hunset
  have hnla : lastAck inc.agreed inc.proto = false := by
    have h := (hmatch0.state_sync hft).2.2.1
    rcases hest.1 with he | he <;> rw [he] at h <;> exact h
  obtain ⟨hreads, hnp⟩ := go_slice_reads_open_compatible config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hRows.handOffs_complete hcs_nm env hmatch0 hcompat
    (fun h => by rw [hnla] at h; cases h)
    hnet hrecvx rfl hsyn hchallenge hurg_ok hurg_new (hports _) htimeH hlocal hret hfits hdispatch
    (hreact _ optUrg) hrs (hstep _ optUrg)
  refine ⟨hrecvx, hreads, ?_, hnone, hsome, hur, hlo, hsignal, hx.2.2.2.2.2.2.2, hframe⟩
  · rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact (by exact_flag hnp)

#print axioms goStep_adv_react_reads

/-- `goStep_slice_react` for an ACK that may advance SND.UNA: the run's row
`c'` with the record's new last log
`procInc inc (.received x m :: (burstEs .. ++ rs))` and the host events
`procEv :: advRest ..` meets every clause of `ProcOut` given the row's
`ProcRowOk`. `hreact`, `hrs` and `hstep` as in `goStep_adv_react_reads`. -/
theorem goStep_adv_react {mem : memory.Memory M Bf Rn Rw Ow}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed (ownConfig cfgOf (slotRecordId at_ c)) secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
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
    -- the receive's own reactions and their RFC justifications
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m optRtt optUrg optCong
        emitCwndRed (inc.own.any Ev.isRebuilt))
    -- further reactions after them
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m ::
          burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs)
    -- the row's `ShiftOff` (`RowReads.shift_off`): settles a crossed handshake at SND.UNA = ISS
    (hoff : TcpLayerTopRowReads.ShiftOff c)
    (hsettle : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.send.una.val < c'.send.una.val → c.karn.seq.val ≤ c'.send.una.val →
      ∃ r, optRtt = some r)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧ keptPeerFin c' = keptPeerFin c6 ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs;
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs;
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) ∧
      (ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
        ProcOut mem laws config key cookieKey deviceMtu s' cs l
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
          at_ c c' init inc x m rest inc' optUrg) := by
  obtain ⟨c5, c6, h6, hk, hearly, hkept, hread⟩ := goStep_adv_react_reads
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hrfin hgeometry history hfin hverd hurgp hce_back hbytes hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch optRtt optCong emitCwndRed hreact rs hrs hstep hoff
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
  refine ⟨hrecvx, hnp, fun hok est => ?_⟩
  exact procOut_of_adv (taken := by rfl) (step := TcpEffect.arrive_open_general_with_timer hrun env.syn_una (hRows.slot_wf at_ c hslot).sack_board) (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
    (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl (.of_no_syn hsyn) hfresh hrs
    hreads gen ends (by rcases state.takesText hest.takesText with e | e | e <;> rw [e] <;> intro h <;> cases h)
    (by rcases state.takesText hest.takesText with e | e | e <;> rw [e] <;> intro h <;> cases h) clk defbit
    adv (fun hn => (hnone hn).2) hsome (hsettle := fun off cl act adv cov => Or.inl (hsettle off cl act adv cov))
    (hloss := hloss) hok est

#print axioms goStep_adv_react

end SliceOut

section SliceStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopFrame (Fld)

variable {M Bf Rn Rw Ow : Type}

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
theorem goStep_adv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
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
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed (ownConfig cfgOf (slotRecordId at_ c)) secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    -- the ACK `arrive_ack_with` selects advances SND.UNA
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val)
    -- what `Tcp.take` furnishes and `GoStep` does traffic not carry
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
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
    -- the receive's own reactions and their RFC justifications
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m optRtt optUrg optCong
        emitCwndRed (inc.own.any Ev.isRebuilt))
    -- further reactions after them
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m ::
          burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs)
    -- the run clears an active Karn marker with timestamps off only when this ACK covers it
    (w_karn_covered : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val)
    -- the receive's RTT sample is the run's own (`ackRttSample`: the echoed timestamp, or
    -- Karn's timed segment), none when the run takes none, and no further reaction is a sample
    (w_rtt_native : ∀ tv : U32, conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg.stamps
          c.incarnation.send.una ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (hrs_rtt : ∀ e ∈ rs, e.isRtt = false)
    -- the native estimate contains the RFC 6298 estimate after the old log
    (w_rtt_contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    -- the host clock after the call
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    -- the row's `ShiftOff` (`RowReads.shift_off`)
    (hoff : TcpLayerTopRowReads.ShiftOff c)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧ keptPeerFin c' = keptPeerFin c6 ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs;
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs;
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto x ∧
      ((∀ f : Fld, f ≠ .snd_sync → f ≠ .edge_sync → f ≠ .written_eq → f ≠ .send_buf_bytes →
        f ≠ .karn_sync → f ≠ .in_names → f ≠ .pair_eq → f ≠ .early_above_next →
        f ≠ .receive_mss_ok → f ≠ .device_mss_sync → f ≠ .v6_device → f ≠ .smss_le_send_mss → f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
        f ≠ .syn_recv_reopened → f ≠ .syn_recv_reopen_log → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
        f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_unacked_fin_sent → f ≠ .syn_unacked_syn_acks → f ≠ .syn_ack_ts_stamps → f ≠ .syn_sent_edge → f ≠ .syn_ack_peer_sync →
        f ≠ .tw_una_max → f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack →
        f ≠ .syn_probe_unanswered →
        f ≠ .sent_le_now → f ≠ .fin_sent_iff → f ≠ .no_abort_call → f ≠ .fin_called_iff →
        f ≠ .settings_sync → f ≠ .path_room → f ≠ .our_syns_ws → f ≠ .rx_ack_window_sync →
        f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_owed_rst →
        f ≠ .listening_eq → f ≠ .phase_eq →
        f ≠ .rcv_sync → f ≠ .window_offered → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes → f ≠ .agreed_scaling_sync → f ≠ .agreed_sack_sync → f ≠ .repair_sack_sync →
        f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor → f ≠ .state_sync →
        f ≠ .live_sync → f ≠ .agreed_sync → f ≠ .ts_sync → f ≠ .ack_timer_unacked →
        f ≠ .no_pending_obl → f ≠ .ack_allowance_sync → f ≠ .sent_before →
        f ≠ .rto_sync → f ≠ .retrans_timer_ge_lastSend → f ≠ .retrans_sync → f ≠ .urgent_sync →
        f ≠ .last_send_rto → f ≠ .unacked_rx_le → f ≠ .window_probe_sync →
        f ≠ .early_last_newest → f ≠ .ka_owed_rxs_due → f ≠ .invalid_ack_sync →
        f ≠ .passive_binding_sync → f ≠ .release_orphaned →
        f.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc') →
        (TcpLayerTopDataGeneralGoTakesText.IssAdv c sg →
          TcpLayerTopDataGeneralGoAdvRow.IssAdvRow deviceMtu (bufLaw laws) (runsLaw laws) l'
            (slotRecordId at_ c') c c' inc inc' x) →
        ProcOut mem laws config key cookieKey deviceMtu s' cs l
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
          at_ c c' init inc x m rest inc' optUrg ∧
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨hstamps, sameName⟩ : c'.agreed.stamps = c.agreed.stamps ∧ slotRecordId at_ c' = slotRecordId at_ c := by
    obtain ⟨-, -, t_agr, -, -, -, -, -, -, t_gen, -⟩ := TcpLayerTopDataGeneralGoHost.go_slice_tail_owes_general
      (config := config) (key := key) hRows hslot hmatch0 env hrecv hseg
      hdisc hce hrst hsyn hack hgo hrun hest.takesText
      hest.kept hrfin hgeometry history
      hfin hverd hce_back hbytes hdata samp hsamp
    exact ⟨by rw [t_agr], TcpLayerTopCloseRowEnd.recordId_same t_gen⟩
  have htime0 : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hsettle := adv_settle hmatch0 hest.hasFourTuple hstamps htime0 w_karn_covered
    w_rtt_native
  obtain ⟨c5, c6, h6, hk, hearly, hkept, hread⟩ := goStep_adv_react (s' := s') hrel hR hRows hslot
    hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd
    hurgp hce_back hbytes hdata hnet m hlocal hret samp hsamp hports hfits hdispatch hfresh
    optRtt optCong emitCwndRed hreact rs hrs hstep hoff (fun off cl act _ _ => hsettle off cl act)
    hloss
  refine ⟨c5, c6, h6, hk, hearly, hkept, ?_⟩
  intro x optUrg es rest inc' l'
  obtain ⟨hrecvx, hnp, himp⟩ := hread
  refine ⟨hrecvx, fun hfields hissRow => ?_⟩
  have hx : x = openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c').toList) samp := by
    show _ = openRx c c.now.val bts arv .process (ce && ecnOn c) _ samp
    rw [hearly, hkept]
  have hxt : x.t = c.now.val := rfl
  have hrsx : ∀ e ∈ rs, Reaction e ∧ e.time = x.t := hrs
  -- The old log's entries are no later than the row's clock.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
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
  -- the arrival and its reactions are no user calls and open nothing; the run keeps the row's
  -- generation, listener port, bound address and released flag
  have advBinding :
      Fld.passive_binding_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
      Fld.release_orphaned.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    have hft := hest.hasFourTuple
    have hwf := hRows.slot_wf at_ c hslot
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ackTail, _⟩ :=
      TcpLayerTopDataGeneralGoAdvTail.go_tail_keep (bufLaw laws) (runsLaw laws) env hmatch0
        hwf.recv_wf hwf.early_runs (hwf.connected hft).window_storage
        (hwf.connected hft).next_le_edge (by have := (hwf.connected hft).edge_lt_limit; omega)
        hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
    obtain ⟨port, bound⟩ := TcpLayerOuter.open_general_keeps_binding hrun
    obtain ⟨⟨owner, sameEnd, -⟩, -⟩ := TcpLayerTopDataGeneralGoAdvTail.orphan_release_after_open_ack
      (l' := l') (nm' := slotRecordId at_ c') (inc' := inc') env hmatch0 hft hgo ackTail
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc (Entry.received x m :: es))
    have hnu : ∀ e ∈ Entry.received x m :: es, ∀ t c0, e ≠ Entry.user t c0 := by
      intro e he t c0 h
      subst h
      rcases List.mem_cons.mp he with h | h
      · cases h
      · rcases adv_reactEntry x.t optRtt optUrg optCong emitCwndRed rs hrsx _ h with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    have haw : awaitsAt (slotRecordId at_ c') (toHostLog l') =
        awaitsAt (slotRecordId at_ c) (toHostLog l) := by
      rw [sameName]
      exact TcpLayerTopCloseArriveClosingGoClasses.awaitsAt_proc_advRest_any _ _ l inc.pair x m x.t
        optRtt optUrg optCong emitCwndRed rs (fun e he => (hrsx e he).1)
    exact ⟨TcpLayerTopFrame.passive_binding_sync_kept hmatch0.passive_binding_sync
        (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) hnu port bound haw,
      TcpLayerTopFrame.release_orphaned_kept (l := l) (nm := slotRecordId at_ c) hmatch0.release_orphaned
        (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) hnu owner sameEnd⟩
  refine (TcpLayerTopDataGeneralGoAdvRow.goStep_adv_procRowOk (s' := s') (x := x) (inc' := inc')
    (l' := l') (es := es) (rest := rest)
    hR hRows hNB hDue (hrel.clock_inv.row_ecn_hold_clock at_ c hslot)
    hslot hcs_nm hmatch0 env hrecv hdec hsg hbts hrep hdisc hce hrst hsyn hack
    hgo hrun hest hrfin hgeometry history hfin hverd hlift hadv hce_back samp hsamp m hx
    (adv_reactEntry x.t optRtt optUrg optCong emitCwndRed rs hrsx) rfl rfl
    (toHostLog_advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs)
    w_karn_covered optRtt _ hes_split
    (tail_noRtt x.t optUrg optCong emitCwndRed rs hrs_rtt) w_rtt_native htime w_rtt_contained
    ?_ (fun hn => absurd hnp hn) hclk hnow' hissRow).elim
    fun hrow hcont => ⟨himp (by rw [← congrArg config.places sameName]; exact hrow) (fun _ => hcont), hcont⟩
  · intro f h1 h1e h2 h3 h4 h5 h6 h7 h8 hdms hv6d hsmss h9 h10 h11 h12 hreopenLog h13 h14 h15 h16 h16s h16a h16t h16e h17 h18 h19 h20 h21 h22 h23
      h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hwo h37 h38 h39 h39s repairField h40 h41 h42 h43 h44 h45 h46
      h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 hka_rxs h57
    by_cases hnpo : f = .no_pending_obl
    · subst hnpo
      exact hnp
    by_cases hpbs : f = .passive_binding_sync
    · subst hpbs
      exact advBinding.1
    by_cases hro : f = .release_orphaned
    · subst hro
      exact advBinding.2
    exact hfields f h1 h1e h2 h3 h4 h5 h6 h7 h8 hdms hv6d hsmss h9 h10 h11 h12 hreopenLog h13 h14 h15 h16 h16s h16a h16t h16e h17 h18 h19 h20 h21
      h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hwo h37 h38 h39 h39s repairField h40 h41 h42 h43
      h44 h45 h46 hnpo h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 hka_rxs h57 hpbs hro

#print axioms goStep_adv

end SliceStep
end TcpLayerTopDataGeneralGoAdvReact
