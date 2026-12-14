import TcpLayer.Lemmas.Frame.DeviceMssSync
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinProcRowOkOfMatch
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.TakeWindowGoFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.EarlyLast
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced.AckAllowanceAndKeepAlivesSnocCwndReduced
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Sack.Newest.Fin
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Frame.BindingKept
import TcpLayer.Lemmas.Frame.Outer.AckWithKeepsBinding
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ProcAdvRestAwaits
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.V6Device

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Infrastructure

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Unified `RowMatchesInc` assembler for open-data peer-`<FIN>` arrivals** (`CloseWait`
duplicate `<FIN>` or bare in-order `<FIN>` on `Established`/`FinWait1`/`FinWait2`):
discharges 49 of the 59 fields of `RowMatchesInc` directly (including `no_pending_obl`
from `AdvReactionOk` + `ReactionStep` via `go_slice_trace_open_compatible` and `ts_sync`),
taking only `PeerFinOpenFields` (the 10 remaining slice-specific fields). -/
theorem peerFin_rowMatchesInc_arm {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l r : List (CallsEv Msg)} {h_ev : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h_ev)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hactOk : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (ce : Bool) (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes deviceMtu key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hcompat : CrossingAckCompatible inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m optRtt optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt optUrg optCong emitCwndRed) rs)
    -- Processed row shape facts
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hrfin' : c'.recv.fin = true)
    (hnow' : c'.now = c.now) (hfin' : c'.send.fin = c.send.fin)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (hagr' : c'.agreed = c.agreed) (hends' : c'.ends = c.ends)
    (hset' : c'.settings = c.settings)
    (hhas' : c'.has_rx_ack_window = true) (hlastw' : c'.last_rx_ack_window = sg.window)
    (hnag' : c'.nagle = c.nagle) (hop' : c'.opened = c.opened)
    (htos' : c'.tos = c.tos) (hhop' : c'.hop_limit = c.hop_limit)
    (hkam' : c'.keep_alive_ms = c.keep_alive_ms) (hutm' : c'.user_timeout_ms = c.user_timeout_ms)
    (hunack_le : c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)
    (hack_arm : c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val)
    (htw_rt' : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (htw_kao' : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (htw_um' : c'.state = .TimeWait → c'.send.una = c'.send.max)
    (hclosing_fin : c'.state = .Closing → c'.send.fin ≠ .None)
    (hprobe_syn : c'.send.una = c'.send.iss → c'.probe_answered = .No)
    -- Slice-specific pre-discharged fields
    (hsnd : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hstate_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state)
    (hrecv_fields : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      Fld.rcv_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_early_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.early_above_next.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.kept_fin_backed.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc')
    -- the receive tail moves RCV.NXT forward only and keeps the right edge
    (hrecv_move : c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.edge = c.recv.edge)
    (hts_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.ts_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (openF : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      PeerFinOpenFields deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hsingle : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      ((burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs).filter Entry.isCongestion).length ≤ 1)
    (hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait)
    -- the congestion closures of the log with the arrival and its reaction
    (hsc : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m :: es))
    (hawaits : awaitsAt (slotRecordId at_ c) (toHostLog (l ++ r)) =
      awaitsAt (slotRecordId at_ c) (toHostLog l) := by awaits_rest) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
  intro x es
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  have hft' : HasFourTuple c'.state := by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss' : c'.state ≠ .SynSent := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hnsr' : c'.state ≠ .SynReceived := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hes : ∀ e ∈ es, ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t optRtt optUrg optCong emitCwndRed (fun e h => (hrs e h).1)
  have hws := cwndOnly_proj hes
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hentries : entries (procInc inc (Entry.received x m :: es)).log =
      entries inc.log ++ [Entry.received x m] ++ es := by rw [procInc_entries]; simp
  have hagreed : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  have hphase : phase inc.agreed inc.proto = .synchronized := env.phase
  have hph1 := TcpLayerTopCloseArriveClosingGoMatch.phase_snoc_synchronized inc.agreed inc.proto x hsyn hphase
  obtain ⟨hpeer1, hpeer_syns, hcrossing, hours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn
  -- The zero-window allowance (`outsideWindow`) owes one more reply, the ACK of RCV.NXT;
  -- no reset is owed either way.
  obtain ⟨hended, hawaiting, hno_rst⟩ : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      ∀ o, Reply.rst o ∉ owedReplies inc.agreed (inc.proto ++ [.received x]) := by
    rcases hverd with hv | hv
    · obtain ⟨h1, h2, -, h4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
        inc.proto x rfl (by show rxVerd c arv.segment = .accept; exact hv) hphase hmatch0.not_ended
      exact ⟨h1, h2, by rw [h4]; exact hmatch0.no_owed_rst⟩
    · obtain ⟨h1, h2, -, h4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside inc.agreed
        inc.proto x rfl (by show rxVerd c arv.segment = .outsideWindow; exact hv) hphase
        hmatch0.not_ended
      refine ⟨h1, h2, fun o ho => ?_⟩
      rw [h4, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | ho
      · exact hmatch0.no_owed_rst o ho
      · cases ho
  obtain ⟨-, -, o_fin, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  obtain ⟨-, -, -, -, -, -, -, -, o_pss, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  obtain ⟨g_settings, g_abort, g_closecall, g_mss, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoLog.go_log (row' := c') (es := Entry.received x m :: es) hmatch0.butKarn
      (fun e he => by
        rcases List.mem_cons.mp he with h | h
        · exact Or.inl ⟨x, m, h⟩
        · exact burstEntry_of_react (hes e h))
      hft hft' hnss' hnsr' hnag' (by rw [hset']) (by rw [hset']) hutm' hkam' (by rw [hset'])
      htos' hhop' hop' (by rw [hagr']) hfin'
  -- Discharge `no_pending_obl` directly from `go_slice_trace_open_compatible` + `hstep`!
  have hnpo : Fld.no_pending_obl.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, hnet0_eq, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
    have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto x :=
      TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
        hrecv rfl hdisc (by rcases hverd with hv | hv <;> rw [hv] <;> intro h <;> cases h) hrst hsyn hack ce
        hce hce_back (fun h0 => (hmatch0.ecn_sync hft).2.2.1 h0 env.peer_syn) [] samp
        (hactOk _ _ _) hrq hsamp
    have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
      intro hla_true
      have h0 := (hmatch0.state_sync hft).2.2.1
      rcases (open_data_state6 hst) with h1 | h1 | h1 | h1 | h1 | h1
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · simp [IsOpenDataState, h1] at hst
      · simp [IsOpenDataState, h1] at hst
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) tcpEndpointConfig
        inc.agreed (entries inc.log) x := by constructor <;> intro h <;> cases h
    have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (cookieKey := cookieKey) (deviceMtu := deviceMtu) (x := x) hR hmatch0.in_names hmem
      ⟨hdst, hsrc⟩
    have hlocal := hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
    obtain ⟨htr_b, hnpo_b⟩ := go_slice_trace_open_compatible config.receive_bytes key net
      (bufLaw laws) (runsLaw laws) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
      (emitCwndRed := emitCwndRed) env hmatch0 hcompat hla htr0 hrecvx rfl hsyn hchallenge
      hurg_ok hurg_new hports htime hlocal hret hreact
    have htr_full := hstep htr_b hnpo_b
    change NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (procInc inc (Entry.received x m :: es)).log) inc.start.isReopened
        ((procInc inc (Entry.received x m :: es)).own.any Ev.isRebuilt)
    rw [procInc_entries, show ((procInc inc (Entry.received x m :: es)).own.any Ev.isRebuilt) =
      inc.own.any Ev.isRebuilt by cookie_flag]
    simpa only [es, x, openRx, List.cons_append, List.append_assoc] using htr_full.2
  -- Send-buffer & `sent_before` fields
  obtain ⟨wf1, wf2, sb, hrepair⟩ := peerFin_send_buf_and_sent_before hR hRows hslot hst hcs_nm hmatch0
    env hgo htk hfin' hes hsnd
  -- `state_sync` transported across `proj es`
  have hst_sync' : Fld.state_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro _
    rw [hproto, hagreed]
    have htw_cw := TcpLayerTopDataGeneralGoAdvRow.cwnd_list (timeWait inc.agreed)
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t).time_wait) (inc.proto ++ [.received x]) (proj es) hws
    have hcl_cw := TcpLayerTopDataGeneralGoAdvRow.cwnd_list (closing inc.agreed)
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t).closing) (inc.proto ++ [.received x]) (proj es) hws
    have hla_cw := TcpLayerTopDataGeneralGoAdvRow.cwnd_list (lastAck inc.agreed)
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t).last_ack) (inc.proto ++ [.received x]) (proj es) hws
    have hfa_cw : ourFinAcked inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        ourFinAcked inc.agreed (inc.proto ++ [.received x]) := by
      unfold ourFinAcked
      rw [TcpLayerTopDataGeneralGoAdvRow.ourFinSeq_cwnd _ _ hws,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws]
    rw [htw_cw, hcl_cw, hla_cw, hfa_cw]
    exact hstate_sync
  -- `crossing_offers`
  have hco' : Fld.crossing_offers.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro _ hne hc hu
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws, hcrossing] at hc
    have hc_set : crossingOptionsSettled (inc.proto ++ [.received x] ++ proj es) =
        crossingOptionsSettled (inc.proto ++ [.received x]) :=
      TcpLayerTopCloseArriveClosingGoRest.crossingOptionsSettled_cwnd _ _ hws
    rw [hproto, hc_set] at hu
    have hu0 : crossingOptionsSettled inc.proto = false := by
      cases h0 : crossingOptionsSettled inc.proto with
      | false => rfl
      | true =>
        rw [TcpLayerTopCloseArriveClosingGoRest.crossingOptionsSettled_mono_rx inc.agreed inc.proto x hsyn h0] at hu
        cases hu
    have hne0 : established inc.agreed inc.proto = false := by
      cases h0 : established inc.agreed inc.proto with
      | false => rfl
      | true =>
        have hcontra := (hmatch0.agreed_sync hft hnss).2.2.2.2.2 h0 hc
        rw [hu0] at hcontra; cases hcontra
    obtain ⟨h1, h2⟩ := hmatch0.crossing_offers hft hne0 hc hu0
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, o_pss, hours, hpeer_syns, hagr']
    exact ⟨h1, h2⟩
  -- `settings_reads`
  have hsr' : Fld.settings_reads.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.settings_reads_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.settings_reads
      (fun e he => by
        rcases hes e he with ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, h0⟩ | ⟨_, _, h0⟩ <;>
          rw [h0] <;> rfl)
      hset'
  have hoff : ∀ f : Fld, f.offIn c'.state = true →
      f.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) := fun f h => f.off_holds h
  have hb := TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot
  have hProbeAt : c'.retrans.probe_at = c.retrans.probe_at := by
    rw [htk.retrans]
    exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sackLen hgo
  have owner := htk.orphaned.trans (TcpLayerTopOpenGoRowRecords.ack_go_release_frame env hgo).1
  obtain ⟨ackPort, ackBound⟩ := TcpLayerOuter.ack_with_keeps_binding hgo
  have hLport : c'.listener_port = c.listener_port := htk.listener_port.trans ackPort
  have hBound : c'.bound = c.bound := htk.bound.trans ackBound
  have hnu : ∀ e ∈ Entry.received x m :: es, ∀ t c0, e ≠ Entry.user t c0 := by
    intro e he t c0 same
    subst same
    rcases List.mem_cons.mp he with h | h
    · cases h
    · rcases hes _ h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hInvAck : c'.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at := by
    have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', step', c2', hstep', -, hout, hin2⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hstep'
    obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    subst hs1 hs2
    have hrange : TcpEffect.AckInside c ack' :=
      TcpEffect.AckInside.of_out hout (by intro h; cases h)
    exact htk.invalid_ack_at.trans (congrArg (fun rc => rc.invalid_ack_at) (hin2 hrange).recv_cold_kept)
  -- The ACK stage keeps the SMSS (`arrive_ack_with_probe_answer_spec`) and the FIN tail keeps
  -- the congestion state.
  have hmss' : c'.congestion.mss = c.congestion.mss := by
    have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    rw [htk.congestion]
    exact (TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning
      env.sacked env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight hgo).2.2
  have hrow : ∀ p, p ∉ peerFinChanged → p.Same c c' := by
    intro p hp
    cases p
    all_goals first
      | exact (hp (by decide)).elim
      | simp only [TcpLayerTopFrame.Part.Same, hProbeAt, hInvAck, hnow', hfin', hiss', hmax', hagr', hends', hnag',
          hop', htos', hhop', hkam', hutm', hset', owner, hLport, Nat.le_refl, and_self]
  have hlog : ∀ o ∈ peerFinKept, o.Kept deviceMtu (slotRecordId at_ c) l inc (l ++ r)
      ((Entry.received x m :: es).map Ev.entry) := by
    intro o ho
    simp only [peerFinKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · intro n hn
      rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
      exact Or.inl hn
    · intro t
      change bytesSent (procInc inc (Entry.received x m :: es)).proto t = bytesSent inc.proto t
      rw [hproto]; exact o_bytes t
    · intro rb' k'
      change TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb' deviceMtu k') inc.agreed
          (procInc inc (Entry.received x m :: es)).proto =
        TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb' deviceMtu k') inc.agreed inc.proto
      rw [hproto]
      exact TcpLayerTopInv.invalidAckAt_append_process_nonReceived _ _ _ _ x rfl
        (fun e he y h => by obtain ⟨t, rfl⟩ := hws e he; cases h)
  have hrest : ∀ f : Fld, f.Touched peerFinChanged peerFinKept = true →
      f.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) := by
    frame_rest
    case passive_binding_sync =>
      exact TcpLayerTopFrame.passive_binding_sync_kept hmatch0.passive_binding_sync
        (procInc_entries inc _) hnu hLport hBound hawaits
    case release_orphaned =>
      exact TcpLayerTopFrame.release_orphaned_kept (l := l) (nm := slotRecordId at_ c)
        hmatch0.release_orphaned (procInc_entries inc _) hnu owner
    case orphan_release =>
      intro _ _ hasFin released
      have notTw : c.state ≠ .TimeWait := by
        rcases env.state with state | state | state | state | state | state <;>
          rw [state] <;> exact conn.State.noConfusion
      rw [procInc_entries]
      exact (hmatch0.orphan_release hft notTw (hfin' ▸ hasFin) (owner ▸ released)).append
        (congrArg (·.fin_timeout_ms) hset')
    case ack_owed_read => exact TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc inc x m es hes
    case smss_le_send_mss =>
      exact TcpLayerTopFrame.smss_le_send_mss_of_mss hmatch0.smss_le_send_mss (fun _ => hft) hagr' hmss'
    case invalid_ack_sync =>
      intro _ rb' k'
      change match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb' deviceMtu k') inc.agreed
          (procInc inc (Entry.received x m :: es)).proto with
        | none => c'.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => c'.incarnation.recv_cold.invalid_ack_at.val = t
      rw [hproto, TcpLayerTopInv.invalidAckAt_append_process_nonReceived _ _ _ _ x rfl
        (fun e he y h => by obtain ⟨t, rfl⟩ := hws e he; cases h), hInvAck]
      exact hmatch0.invalid_ack_sync hft rb' k'
    case early_last_newest =>
      have hwf := hRows.slot_wf at_ c hslot
      obtain ⟨rs1, hrs1, hnext1, hdone1, hkept1, -, hsa1, -, hq1⟩ := hmatch0.rcv_sync hft hnss
      obtain ⟨rs', hrs', -, hdone', -⟩ := hrecv_fields.1 hft' hnss'
      have hrs'' : receiveState inc.agreed (inc.proto ++ [.received x] ++ proj es) = some rs' := by
        rw [← hproto]
        exact hrs'
      have hafter : receiveState inc.agreed (inc.proto ++ [.received x]) = some rs' :=
        (TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
          (proj es) hws).1.symm.trans hrs''
      cases hcf : c.recv.fin
      · -- the arrival consumed the peer's FIN
        have hruns := hwf.early_runs
        exact TcpLayerTopDataGeneralGoEarlyLast.earlyLastNewest_of_finConsumed (runsLaw laws)
          env.peer_syn hsyn rfl rfl env.next_lo (hwf.connected hft).next_le_edge env.wnd_le
          (by have := hseg.text; have := hseg.text_le; show arv.segment.data.length ≤ 1073741824; omega) hsa1 hrs1 hnext1 (hdone1.trans hcf)
          (hkept1 hcf) hq1 (hmatch0.early_above_next hft) (hmatch0.kept_fin_backed hft)
          (fun r hr => ⟨TcpLayerTopDataRunsMem.apart_mem_lt hruns.apart hr,
            by have := (hruns.within r hr).2; omega⟩)
          hproto rfl (fun e he => by obtain ⟨t, rfl⟩ := hws e he; rfl)
          ⟨rs', hafter, hdone'.trans hrfin'⟩
      · -- the peer's FIN was consumed before: no arrival names a newest octet
        refine TcpLayerTopSackNewest.earlyLastNewest_of_none fun y hy _ => ?_
        rw [hproto, TcpLayerTopSackNewest.newestOctet_append_nonrx _ _ _
          (fun e he => by obtain ⟨t, rfl⟩ := hws e he; rfl)] at hy
        change newestOctet inc.agreed (inc.proto ++ [.received x]) y = true at hy
        obtain ⟨_, _, _, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
          (by rw [hcs_nm]; simp)
        have hfinAt := TcpLayerTopCloseArriveTwSpec.receiveState_fin_of_finDone htr.events_ok hrs1
          (hdone1.trans hcf)
        rw [TcpLayerTopSackNewest.newestOctet_snoc_received_finDone _ _ x hrs1 hfinAt env.peer_syn
          (by rw [hnext1]; rfl)] at hy
        cases hy
    case stream_closed =>
      show StreamClosed deviceMtu (network inc.pair) inc.agreed
        (entries (procInc inc (Entry.received x m :: es)).log)
      rw [procInc_entries]
      exact hsc
    case probe_at_sync =>
      have hntw : c.state ≠ .TimeWait := by
        intro h0; rw [h0] at hst; exact hst
      show ProbeAtSync c' inc.agreed (procInc inc (Entry.received x m :: es)).proto
      rw [hproto]
      refine TcpLayerTopCloseArriveClosingGoRest.probeAt_after_rx hmatch0.probe_at_sync hft hntw
        hProbeAt huna_ge (by rw [hmax']) ?_ ?_ hws ?_
      · rcases hst'3 with h | h | h <;> rw [h] <;> exact nofun
      · intro hs
        rcases hs with hs | hs
        · exact absurd hs hnss'
        · exact absurd hs hnsr'
      · intro he
        have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
          (open_data_state6 hst) (by rw [hcs_nm]; simp) hmatch0
        have hs1 := (hsnd hft' (by rw [hiss', hmax']; exact hiss_max)).2.1
        change (sndState inc.agreed (procInc inc (Entry.received x m :: es)).proto).una = _ at hs1
        rw [hproto, (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es)
          hws).1, ← TcpLayerTopDataUserHelpers.sndState_snoc, he] at hs1
        rw [hs1, env.snd_una]
    case not_ended =>
      change ended (procInc inc (Entry.received x m :: es)).proto = false
      rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ended_cwnd _ _ hws]; exact hended
    case not_awaiting_rst =>
      change awaitingRstClose (procInc inc (Entry.received x m :: es)).proto = false
      rw [hproto, TcpLayerTopDataGeneralGoAdvRow.awaitingRstClose_cwnd _ _ hws]; exact hawaiting
    case not_pending_abort =>
      change pendingAbort (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto = false
      rw [hproto, hagreed]; exact TcpLayerTopDataGeneralGoAdvRow.pendingAbort_rx_cwnd _ _ _ _ hws
    case no_abort_call => exact g_abort
    case syn_ack_ts_stamps =>
      exact TcpLayerTopInv.syn_ack_ts_stamps_of_live hmatch0.syn_ack_ts_stamps hft
        (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> intro h <;> cases h)
        (by rw [hagr'])
        (by
          rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours])
    case no_owed_rst =>
      change ∀ o, Reply.rst o ∉ owedReplies (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto
      rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws]
      exact hno_rst
    case no_pending_obl => exact hnpo
    case pair_eq => intro _; rw [hends']; exact hmatch0.pair_eq hft
    case phase_eq =>
      change phase (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto = rowPhase c'
      rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.phase_cwnd _ _ _ hws, hph1]
      unfold rowPhase; rcases hst'3 with h0 | h0 | h0 <;> rw [h0]
    case listening_eq =>
      change listening (entries (procInc inc (Entry.received x m :: es)).log) =
        (match c'.state with | .Listen => true | _ => false)
      have hl1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
        tcpEndpointConfig (entries inc.log) x m rfl hsyn hmatch0.not_ended).2.2.2.2.2.2.2.2.2.1
      rw [hentries, TcpLayerTopDataGeneralGoAdvRow.listening_react _ _ hes, hl1, hmatch0.listening_eq]
      rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · simp [IsOpenDataState, h0] at hst
      · simp [IsOpenDataState, h0] at hst
    case listen_sync => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_sent_syns => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_passive => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_reopened => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_reopen_log => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_not_resumed => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_listen_carried => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_crossing_offer => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case agreed_scaling_sync =>
      intro _ _; rw [hagr', hproto, o_pss, hpeer_syns]; exact hmatch0.agreed_scaling_sync hft hnss
    case agreed_sack_sync =>
      intro _ _ _
      rw [hagr', hproto,
        TcpLayerTopDataGeneralGoAdvRow.cwnd_list TcpProtoSpec.peerSyn
          (fun p _ => TcpLayerTopInv.peerSyn_snoc_nonRx_keep p _ (fun _ h => by cases h)) _ _ hws,
        TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hpeer1, hours]
      exact hmatch0.agreed_sack_sync hft hnss (open_data_state_ne hst).2.1
    case repair_sack_sync =>
      intro _
      rw [hrepair, hagr']
      exact hmatch0.repair_sack_sync hft
    case live_sync =>
      intro _
      refine ⟨?_, fun h => absurd h hnss'⟩
      change connectionLive inc.agreed (entries (procInc inc (Entry.received x m :: es)).log)
        inc.start.isReopened = true
      rw [hentries, TcpLayerTopDataGeneralGoAdvRow.connectionLive_react _ _ _ _ hes,
        TcpLayerTopDataProcSnd.connectionLive_snoc_process_open inc.agreed (entries inc.log)
          x m inc.start.isReopened rfl hphase hph1 hmatch0.not_ended]
      exact (hmatch0.live_sync hft).1
    case state_sync => exact hst_sync'
    case fin_called_iff => intro _; exact g_closecall
    case fin_in_closing =>
      intro hcl
      rcases hcl with h0 | h0 | h0 | h0 | h0
      · rcases hst'3 with h1 | h1 | h1 <;> rw [h1] at h0 <;> cases h0
      · rcases hst'3 with h1 | h1 | h1 <;> rw [h1] at h0 <;> cases h0
      · exact hclosing_fin h0
      · rcases hst'3 with h1 | h1 | h1 <;> rw [h1] at h0 <;> cases h0
      · have hof := hmatch0.fin_sent_iff hft
        cases hf : c.send.fin with
        | None =>
          exfalso
          have hst_tw := (hst_sync' hft').1
          rw [h0] at hst_tw
          have hofa : ourFinAcked inc.agreed (procInc inc (Entry.received x m :: es)).proto = true := by
            unfold timeWait at hst_tw
            exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hst_tw).1).2
          unfold ourFinAcked at hofa
          rw [hproto, o_fin, hof.2 (Or.inl hf)] at hofa; cases hofa
        | Queued => rw [hfin', hf]; intro hc; cases hc
        | Sent _ => rw [hfin', hf]; intro hc; cases hc
    case fin_sent_iff => intro _; rw [hfin', hproto, o_fin]; exact hmatch0.fin_sent_iff hft
    case snd_sync => exact hsnd
    case unsent_syn_no_syns =>
      intro _ h
      exfalso
      have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
      have hlt := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
        (open_data_state6 hst) hlast hmatch0
      have h1 := congrArg UScalar.val hmax'; have h2 := congrArg UScalar.val hiss'; omega
    case rcv_sync => exact hrecv_fields.1
    case unacked_rx_le =>
      obtain ⟨hnx, hed⟩ := hrecv_move
      have hwnd := env.wnd_le
      show UnackedRxLe c'.state c'.recv.next.val c'.recv.edge.val
        (procInc inc (Entry.received x m :: es)).agreed (procInc inc (Entry.received x m :: es)).proto
      rw [hagreed]
      refine unackedRxLe_arrival hmatch0.unacked_rx_le (fun _ => hft) (fun h => absurd h hnss')
        (fun _ => ⟨rfl, hnx, Nat.le_of_eq (by rw [hed])⟩) x (proj es) hproto
        (fun r h => by obtain ⟨t, ht⟩ := hws _ h; cases ht) (fun h => absurd h hnss') ?_
        (fun _ => by
          rw [hed]
          have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl
          omega)
      intro hft0 _
      obtain ⟨rs', h1, h2, -⟩ := hrecv_fields.1 hft0 hnss'
      rw [hproto] at h1
      exact ⟨rs', h1, h2⟩
    case rx_ack_window_sync =>
      exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go hes rfl hack hhas' hlastw' hseg.window
    case rx_urgent_sync => intro _ _ h; rw [hrfin'] at h; cases h
    case agreed_sync =>
      intro _ _
      rw [hagr', hends', hagreed, hproto]
      obtain ⟨hmss, hrcv, hsnd0, hts, hpaws, -⟩ := hmatch0.agreed_sync hft hnss
      -- An established log with crossed SYNs has processed the ACK of our SYN
      -- (`crossingAckSeen_of_established`, RFC 9293 section 3.10.7.4), so its options are settled.
      refine ⟨hmss, hrcv, hsnd0, hts, hpaws, fun hest' hc => ?_⟩
      unfold crossingOptionsSettled
      rw [TcpProtoSpec.crossingAckSeen_of_established _ hest' hc]
      rfl
    case our_syns_ws =>
      change crossingSyns (procInc inc (Entry.received x m :: es)).proto = false → _
      rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws,
        TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hcrossing, hours]
      exact hmatch0.our_syns_ws
    case ts_sync => exact hts_sync
    case settings_sync => exact g_settings
    case cong_sync => exact openF.cong_sync
    case cubic_sync =>
      exact peerFin_cubic_sync env hmatch0 hst hgo htk hsyn hset' hiss' hmax' huna_ge hes hsingle
        (fun est fast => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm
          hmatch0 hft est fast)
        hsnd openF.cong_sync hsynEpoch
    case ecn_sync => exact openF.ecn_sync
    case owed_sync => exact openF.owed_sync
    case receive_mss_ok =>
      intro _
      rw [hagr', hends']
      exact hmatch0.receive_mss_ok hft
    case device_mss_sync =>
      exact TcpLayerTopFrame.device_mss_sync_kept hmatch0.device_mss_sync (fun _ => hft) hagr' hends'
    case v6_device =>
      exact TcpLayerTopFrame.v6_device_frame hmatch0.v6_device (fun _ => hft) (by rw [hends'])
    case path_room =>
      intro e he t n hmtu
      rw [hproto] at he
      rcases List.mem_append.mp he with hn | hn
      · rcases List.mem_append.mp hn with hn | hn
        · exact hmatch0.path_room e hn t n hmtu
        · rw [List.mem_singleton] at hn; subst e; rcases hmtu with hm' | hm' <;> cases hm'
      · obtain ⟨t', rfl⟩ := hws e hn; rcases hmtu with hm' | hm' <;> cases hm'
    case syn_unacked_no_text => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_ack_peer_sync => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case early_fin_below_edge => intro _ h; rw [hrfin'] at h; cases h
    case syn_unacked_fin_sent =>
      intro _ hui _
      have hui0 : c.send.una = c.send.iss := by
        apply UScalar.eq_of_val_eq
        have h1 := congrArg UScalar.val hui; have h2 := congrArg UScalar.val hiss'
        have := env.iss_le_una; omega
      have hfw : c.state = .FinWait1 ∨ c.state = .Closing := by
        rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 hui0 with h | h | h | h
        · rw [h] at hst; exact hst.elim
        · rw [h] at hst; exact hst.elim
        · exact Or.inl h
        · exact Or.inr h
      rw [hfin']; exact hmatch0.syn_unacked_fin_sent hft hui0 hfw
    case syn_unacked_syn_acks =>
      intro _ hui _ hnc s hs
      have hui0 : c.send.una = c.send.iss := by
        apply UScalar.eq_of_val_eq
        have h1 := congrArg UScalar.val hui; have h2 := congrArg UScalar.val hiss'
        have := env.iss_le_una; omega
      have hnc0 : crossingSyns inc.proto = false := by
        have h : crossingSyns (procInc inc (Entry.received x m :: es)).proto = false := hnc
        rwa [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws, hcrossing] at h
      have hs0 : s ∈ ourSyns inc.proto := by
        have h : s ∈ ourSyns (procInc inc (Entry.received x m :: es)).proto := hs
        rwa [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours] at h
      rw [hagr']
      exact hmatch0.syn_unacked_syn_acks hft hui0 hnss hnc0 s hs0
    case syn_ack_ts_offer =>
      intro _ hui _ hnil syn hp
      have hui0 : c.send.una = c.send.iss := by
        apply UScalar.eq_of_val_eq
        have h1 := congrArg UScalar.val hui; have h2 := congrArg UScalar.val hiss'
        have := env.iss_le_una; omega
      have hnil0 : ourSyns inc.proto = [] := by
        have h : ourSyns (procInc inc (Entry.received x m :: es)).proto = [] := hnil
        rwa [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours] at h
      have hps : peerSyns (procInc inc (Entry.received x m :: es)).proto = peerSyns inc.proto := by
        rw [hproto, o_pss, hpeer_syns]
      have hp0 : peerInitialSyn inc.proto = some syn := by
        have h : peerInitialSyn (procInc inc (Entry.received x m :: es)).proto = some syn := hp
        rwa [TcpLayerTopInv.peerInitialSyn_of_peerSyns_eq hps] at h
      obtain ⟨pre, e, hf, hv⟩ := hmatch0.syn_ack_ts_offer hft hui0 hnss hnil0 syn hp0
      refine ⟨pre, e, ?_, ?_⟩
      · rw [hentries, List.append_assoc]; exact TcpLayerTopInv.synTaken_find_append hf
      · rw [hagr']; exact hv
    case ecn_setup_syn_ack =>
      intro _ _ hui
      rw [hproto, o_pss, hpeer_syns]
      have hui0 : c.send.una = c.send.iss := by
        apply UScalar.eq_of_val_eq
        have h1 := congrArg UScalar.val hui; have h2 := congrArg UScalar.val hiss'
        have := env.iss_le_una; omega
      exact hmatch0.ecn_setup_syn_ack hft (by rwa [← hagr']) hui0
    case urgent_sync => exact openF.urgent_sync
    case alive_sync => exact openF.alive_sync
    case ack_allowance_sync =>
      exact TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react hmatch0.butKarn hft hnss hws
        hproto rfl rfl hunack_le
    case ack_timer_unacked =>
      intro _ _ hne
      exact hack_arm hne
    case syn_probe_unanswered => intro _ hui; exact hprobe_syn hui
    case tw_una_max => exact fun htw => ⟨htw_um' htw, htw_kao' htw⟩
    case syn_sent_edge => exact fun h => absurd h hnss'
    case tw_retransmit_clear => exact htw_rt'
    case settings_reads => exact hsr'
    case retrans_sync => exact openF.retrans_sync
    case rto_sync => exact openF.rto_sync
    case retrans_timer_ge_lastSend => exact openF.retrans_timer_ge_lastSend
    case last_send_rto => exact openF.last_send_rto
    case karn_sync => exact openF.karn_sync
    case sent_before => exact sb
    case written_eq => exact wf1
    case send_buf_bytes => exact wf2
    case recv_buf_bytes => exact hrecv_fields.2.1
    case recv_early_bytes => exact hrecv_fields.2.2.1
    case early_above_next => exact hrecv_fields.2.2.2.1
    case kept_fin_backed => exact hrecv_fields.2.2.2.2
    case rx_urgent_floor => intro _ _ h; rw [hrfin'] at h; cases h
    case crossing_offers => exact hco'
    case ka_owed_rxs_due =>
      exact TcpLayerTopDataGeneralGoAckObs.kaOwedRxsDue_of_alive_sync rfl hes openF.alive_sync
  exact TcpLayerTopFrame.rowMatchesInc_frame hmatch0 hb peerFinChanged hrow peerFinKept hlog hrest

#print axioms peerFin_rowMatchesInc_arm

/-- `peerFin_rowMatchesInc_arm` from the old row's unacknowledged count kept or raised by one and
the delayed-ACK timer kept or armed over unacknowledged segments. -/
theorem peerFin_rowMatchesInc {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l r : List (CallsEv Msg)} {h_ev : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h_ev)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hactOk : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (ce : Bool) (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes deviceMtu key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hcompat : CrossingAckCompatible inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m optRtt optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt optUrg optCong emitCwndRed) rs)
    -- Processed row shape facts
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hrfin' : c'.recv.fin = true)
    (hnow' : c'.now = c.now) (hfin' : c'.send.fin = c.send.fin)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (hagr' : c'.agreed = c.agreed) (hends' : c'.ends = c.ends)
    (hset' : c'.settings = c.settings)
    (hhas' : c'.has_rx_ack_window = true) (hlastw' : c'.last_rx_ack_window = sg.window)
    (hnag' : c'.nagle = c.nagle) (hop' : c'.opened = c.opened)
    (htos' : c'.tos = c.tos) (hhop' : c'.hop_limit = c.hop_limit)
    (hkam' : c'.keep_alive_ms = c.keep_alive_ms) (hutm' : c'.user_timeout_ms = c.user_timeout_ms)
    (hunack' : c.recv.unacknowledged.val ≤ c'.recv.unacknowledged.val ∧
      c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)
    (htimer_ack' : c'.state ≠ .TimeWait →
      c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val)
    (htw_rt' : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (htw_ack' : c'.state = .TimeWait → c'.timers.ack = seq.FAR)
    (htw_kao' : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (htw_um' : c'.state = .TimeWait → c'.send.una = c'.send.max)
    (hclosing_fin : c'.state = .Closing → c'.send.fin ≠ .None)
    (hprobe_syn : c'.send.una = c'.send.iss → c'.probe_answered = .No)
    -- Slice-specific pre-discharged fields
    (hsnd : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hstate_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state)
    (hrecv_fields : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      Fld.rcv_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_early_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.early_above_next.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.kept_fin_backed.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc')
    -- the receive tail moves RCV.NXT forward only and keeps the right edge
    (hrecv_move : c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.edge = c.recv.edge)
    (hts_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.ts_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (openF : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      PeerFinOpenFields deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hsingle : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      ((burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs).filter Entry.isCongestion).length ≤ 1)
    (hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait)
    -- the congestion closures of the log with the arrival and its reaction
    (hsc : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m :: es))
    (hawaits : awaitsAt (slotRecordId at_ c) (toHostLog (l ++ r)) =
      awaitsAt (slotRecordId at_ c) (toHostLog l) := by awaits_rest) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  apply peerFin_rowMatchesInc_arm (cookieKey := cookieKey) (deviceMtu := deviceMtu) (hawaits := hawaits) (hunack_le := hunack'.2)
    (hack_arm := peerFin_ackArm_of_tw htw_ack' fun htw hne => by
      rcases htimer_ack' htw with hsame | hpos
      · rw [hsame] at hne
        exact Nat.lt_of_lt_of_le (hmatch0.ack_timer_unacked hft hnss hne) hunack'.1
      · exact hpos) <;> assumption

/-- `peerFin_rowMatchesInc_arm` when an armed delayed-ACK timer after the step is either
the one before it or backed by unacknowledged segments (including on entry to TIME-WAIT). -/
theorem peerFin_rowMatchesInc_of_ackTimer {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l r : List (CallsEv Msg)} {h_ev : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h_ev)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hactOk : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (ce : Bool) (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes deviceMtu key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hcompat : CrossingAckCompatible inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m optRtt optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt optUrg optCong emitCwndRed) rs)
    -- Processed row shape facts
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hrfin' : c'.recv.fin = true)
    (hnow' : c'.now = c.now) (hfin' : c'.send.fin = c.send.fin)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (hagr' : c'.agreed = c.agreed) (hends' : c'.ends = c.ends)
    (hset' : c'.settings = c.settings)
    (hhas' : c'.has_rx_ack_window = true) (hlastw' : c'.last_rx_ack_window = sg.window)
    (hnag' : c'.nagle = c.nagle) (hop' : c'.opened = c.opened)
    (htos' : c'.tos = c.tos) (hhop' : c'.hop_limit = c.hop_limit)
    (hkam' : c'.keep_alive_ms = c.keep_alive_ms) (hutm' : c'.user_timeout_ms = c.user_timeout_ms)
    (hunack' : c.recv.unacknowledged.val ≤ c'.recv.unacknowledged.val ∧
      c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)
    (hack_timer' : c'.timers.ack ≠ seq.FAR →
      c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val)
    (htw_rt' : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (htw_kao' : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (htw_um' : c'.state = .TimeWait → c'.send.una = c'.send.max)
    (hclosing_fin : c'.state = .Closing → c'.send.fin ≠ .None)
    (hprobe_syn : c'.send.una = c'.send.iss → c'.probe_answered = .No)
    -- Slice-specific pre-discharged fields
    (hsnd : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hstate_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state)
    (hrecv_fields : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      Fld.rcv_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_early_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.early_above_next.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.kept_fin_backed.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc')
    -- the receive tail moves RCV.NXT forward only and keeps the right edge
    (hrecv_move : c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.edge = c.recv.edge)
    (hts_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.ts_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (openF : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      PeerFinOpenFields deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hsingle : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      ((burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs).filter Entry.isCongestion).length ≤ 1)
    (hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait)
    -- the congestion closures of the log with the arrival and its reaction
    (hsc : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m :: es))
    (hawaits : awaitsAt (slotRecordId at_ c) (toHostLog (l ++ r)) =
      awaitsAt (slotRecordId at_ c) (toHostLog l) := by awaits_rest) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  apply peerFin_rowMatchesInc_arm (cookieKey := cookieKey) (deviceMtu := deviceMtu) (hawaits := hawaits) (hunack_le := hunack'.2)
    (hack_arm := fun hne => by
      rcases hack_timer' hne with hsame | hpos
      · rw [hsame] at hne
        exact Nat.lt_of_lt_of_le (hmatch0.ack_timer_unacked hft hnss hne) hunack'.1
      · exact hpos) <;> assumption

end Infrastructure

#print axioms peerFin_rowMatchesInc

end TcpLayerTopCloseArrivePeerFinResidual
