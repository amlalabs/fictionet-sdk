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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Fin.Log
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.Recv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.State
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.Timers.PeerFinInOrderTimers
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.Timers.PeerFinInOrderTsAndProbes
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BareFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinProcRowOkOfMatch
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRowMatchesIncOfAckTimer
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Host.TakeGeneralGoSameAckQuiet
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.HoldEnd
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Spec
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.SameAckEcnWalk
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.PeerFin.ScPinAdv
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.Go.Bare
import TcpLayer.Lemmas.Data.General.OpenBranch.Forgotten

/-! # TcpLayerTopCloseArrivePeerFinResidual: FIN-WAIT-2 to TIME-WAIT: ProcRowOk -/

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
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **`Fld.cong_sync` on the bare in-order `<FIN>` in `FinWait2` at an ACK that does not advance**
(`FinWait2 → TimeWait`, `SEG.ACK ≤ SND.UNA`: the same ACK or an old one), for the record's new log with `quietReaction` after the receive. With
SND.UNA = SND.MAX (`TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max`) the SACK check cannot enter fast recovery, so the
ACK check keeps the recovery state (`same_ack_congestion`), and a `<FIN>` is no duplicate ACK, so
no congestion record answers a fast retransmit. With no outstanding octets, any round whose
count is reset by SACK ingest has no send left to count. -/
theorem peerFin_finWait2_same_ack_cong_sync {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfw2 : c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htaken : c'.recv.fin = true)
    {a : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok a)
    (hle : a.val ≤ c.send.una.val)
    (reduced : Bool) (u : Option Nat) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' x.t reduced))) := by
  intro x
  obtain ⟨hum, -⟩ := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerHas.has_eq] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin)
  have hnodup_cond : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = sg.window) := by
    intro h; rw [hfin_u8] at h; exact Bool.noConfusion h.2.1
  obtain ⟨cg, c3, hframe, -, -, hnodup, hentry, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
      (Or.inr (Or.inr (Or.inl hfw2))) hgo hlift hle
  have hc3 : c3.recovery = c.congestion.recovery := by
    have e := congrArg congestion.Congestion.recovery (hnodup (fun _ _ => hnodup_cond)).1
    exact e.trans hframe.recovery_kept
  have hkept : c2.congestion.recovery = c.congestion.recovery := by
    rcases hentry with ⟨same, -⟩ | ⟨r3, -, pre, entered, -⟩
    · rw [same]; exact hc3
    · exfalso
      have hlt := entered.2.2.1
      rw [pre.1, pre.2.1, hum] at hlt
      exact Nat.lt_irrefl _ hlt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inr hfw2))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hpass hgo hrun htaken
  exact peerFin_est_bare_same_ack_cong_sync hmatch0 env
    (peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hfw2])
      (by rw [hfw2]; intro h; cases h))
    hseg hack hfin hgo htk hlift hle hkept reduced _ (optEntry_urgent x.t u)

/-- **Discharged `FinWait2 → TimeWait` in-order `<FIN>` (text or none, `c'.recv.fin = true`) `ProcRowOk` + `AdvReactionOk` +
`ReactionStep`**: proves `c.send.una = c.send.max`, discharges `AdvReactionOk` (when
`optCong = none`), ALL 34 outer `ProcRowOk` fields, and **57/59 `RowMatchesInc` fields**
(including `alive_sync` from `hpr_off` — zero residual under `RowRecords` — `owed_sync` from
the owed ACK's serial window, `retrans_sync` and `retrans_timer_ge_lastSend` vacuously via `una = max`,
`rto_sync`, `last_send_rto`, `karn_sync`, `urgent_sync`, `time_wait_exact`, `tw_una_max`,
`tw_probe_clear`, `tw_retransmit_clear`), leaving only `cong_sync`, `ecn_sync`,
`hpr_off`, and `ReactionStep`. -/
theorem peerFin_finWait2_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hfw2 : c.state = .FinWait2) (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hverd : rxVerd c arv.segment = .accept)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (htaken : c'.recv.fin = true)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hactOk : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hack_le : ack.val ≤ c.send.max.val)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
        (sampOf (runsLaw laws) c sg.stamps ack tv))]) = true)
    (hpr_off : c.idle = .Off → c.probes_unanswered = 0#u8)
    (hleaf :
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
      let rs : List (Entry Msg) :=
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false) rs) :
    let samp := sampOf (runsLaw laws) c sg.stamps ack tv
    let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
    ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
        x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' ∧
      (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw2]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨hum, _, at0, hfin0, hat0_lt⟩ :=
    TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
  have hsamp_none : sampOf (runsLaw laws) c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
  have hrtt_none : rttOf (runsLaw laws) c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
  rw [hsamp_none, hrtt_none]
  rw [hsamp_none] at hready
  have hstep := @hleaf
  -- the witnesses: no congestion record in the burst, the same-ACK quiet reaction after it
  -- (SND.UNA = SND.MAX, so the ACK check runs no duplicate step and enters no recovery)
  let rs : List (Entry Msg) := TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
    (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))
  have hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val := fun e he =>
    ⟨TcpLayerTopDataGeneralGoSameAckReact.quietReact_reaction
        (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet _ _ _ _ e he),
      TcpLayerTopDataGeneralGoSameAckFields.quietReaction_time _ _ _ _ e he⟩
  have hrs_nortt : ∀ e ∈ rs, e.isRtt = false := fun e he => by
    rcases TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet _ _ _ _ e he with
      ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
    (open_data_state6 hopen) (by rw [hcs_nm]; simp) hmatch0
  have hreact_full : AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
      (entries inc.log) (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)
      m none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false (inc.own.any Ev.isRebuilt) :=
    peerFin_nonAdv_advReactionOk_urg hmatch0 env hft hiss_max hseg hack hgo hlift hnadv _
  refine ⟨none, false, rs, hreact_full, hrs, hstep, ?_⟩
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
  let es := burstEs x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false ++ rs
  let rest := advRest (slotRecordId at_ c) x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  have hes_nortt : ∀ e ∈ es, e.isRtt = false := burstEs_nortt hrs_nortt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _, hack_owed', howes', hnext', _, hearly0, hrep', hgen, hends', _, _, hnow', _, _, hbuf_k⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
  have hrfin' : c'.recv.fin = true := htaken
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrq, _, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_log hRows hslot hmatch0 env (Or.inr (Or.inr hfw2))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
      none (Bool.or_eq_true_iff.mpr (Or.inl hready))
  obtain ⟨hring_in, hearly_cap_in, hearly_runs_in, -, hirs_in, hedge_in, hnext_ge_in,
      hnext_le_in⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrderRecv.peerFin_in_order_ring hRows hslot hmatch0 env (Or.inr (Or.inr hfw2))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hgo hrun htaken
  obtain ⟨htw_st, _, _, _, htw_ent, hst_sync, _, _, htw_ex0⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_finWait2_in_order_state_sync hR hRows hslot
      hcs_nm hmatch0 env hfw2 hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks
      hgo hrun htaken none hready
  obtain ⟨hcms', hst'3, _, hntw_t, hrto_fl, hpers_fl, hut_v, hidle_pos, hidle_ex,
      hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm',
      hirs', hedge', hunack_le, hack_arm, htw_kao', hon_pr, hpa_eq⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inr (Or.inr hfw2))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
      htaken (fun _ => hum)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot)
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs hle => by
    rw [hfin0] at hs; cases hs; omega
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hfw2]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hum' : c'.send.una = c'.send.max := by
    apply UScalar.eq_of_val_eq
    have h1 := le_trans g_un g_nm
    have h2 := congrArg UScalar.val g_max
    have h3 := congrArg UScalar.val hum
    omega
  have hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
      (Or.inr (Or.inr hfw2)) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  obtain ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩ := peerFin_nonAdv_rto_last_karn_urgent
    (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (m := m) (bts := bts) hRows hslot hopen hmatch0
    env hseg hack (Or.inl hfin) hgo htk hlift hnadv hiss_max hestL hready hes hes_nortt hrec.records.1.rto_est_sync
  obtain ⟨hts', hpr_off_eq⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_ts_and_probes (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh hnoKept hseg hrst hsyn
    hack hfin hverd hbytes hchecks hgo hrun htaken hst'3
    (arv.ce && ecnOn c) [] none hes
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  have halive' : Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).connected hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).connected hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩)
      (TcpLayerTopDataGeneralGo.go_forgets_keep_alive hseg hrst hsyn hack hchecks hgo hrun)
      (fun hntw => absurd htw_st hntw)
  have howed' : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    peerFin_bare_owed_sync hmatch0 env hft hgo htk
      (fun h => by
        have o_un := ((hRows.slot_wf at_ c hslot).connected hft).una_le_next
        have := congrArg UScalar.val h; omega)
      rfl hverd hes hack_owed'
      hnext_ge_in hnext_le_in
      hedge'
  have hretrans' : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := fun _ hlt => by rw [hum'] at hlt; omega
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) :=
    fun _ _ hlt => by rw [hum'] at hlt; omega
  have hrecv' := TcpLayerTopCloseArrivePeerFinInOrderRecv.peerFin_in_order_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh hnoKept hseg
    hrst hsyn hack hfin hverd hbytes hdata hgo hrun htaken none (Bool.or_eq_true_iff.mpr (Or.inl hready)) hes
  have hcong' : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hrid : slotRecordId at_ c' = slotRecordId at_ c := by unfold slotRecordId; rw [hgen]
    have h := peerFin_finWait2_same_ack_cong_sync (l' := l ++ r_evs) (m := m) (bts := bts) hR hRows hslot hcs_nm
      hmatch0 env hfw2 hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes
      hchecks hgo hrun htaken hlift (by rw [hum]; exact hack_le)
      (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
    rw [hrid] at h
    have hes_u : es = TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (fun n => Entry.report x.t (.urgent n)) ++ rs := burstEs_urg_eq _ _ _
    rw [hes_u]
    exact h
  -- `ecn_sync`: SND.UNA = SND.MAX, so the ACK check takes no SACK entry and the bare `<FIN>` starts
  -- no duplicate ACK; the ECN state is the `handle_ece` step's (`same_ack_ecn_walk`,
  -- `same_ack_handle_ece`) with the tail's CE and `<CWR>` steps (`peerFin_tail_ecn`); the row enters
  -- TIME-WAIT, whose retransmission timer is off (`seq.FAR`).
  have hecn' : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    have hle : ack.val ≤ c.send.una.val := by rw [hum]; exact hack_le
    obtain ⟨ack0, hlift0, hlo0, -⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift0
    have hlo1 : c.send.una.val - c.send.max_window.val ≤ ack.val := by
      rw [TcpLayerArrive.ok_inj hlift0]; exact hlo0
    have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
        (hRows.cold_mask_sound _ _ hslot) hlift hgo).recv_kept
    have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
    have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
      (by rw [hrecv2]; exact env.next_lim) hfromtw2
    obtain ⟨tc1, tc2, tc3, tc4⟩ := TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg
      (if sackUsed c decoded sg arv.ce then arv.ce else false)
    rw [← htail] at tc1 tc2 tc3 tc4
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    have hcex : x.d.ceHonored =
        ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
      (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
        (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
        (fun hc hecn =>
          TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
    have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
      have h1 := TcpLayerArrive.has_fin sg.flags
      rw [TcpLayerHas.has_eq] at h1
      exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin)
    -- the ACK check: recovery kept (SND.UNA = SND.MAX refutes the SACK entry)
    have hnodup_cond : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = sg.window) := by
      intro h; rw [hfin_u8] at h; exact Bool.noConfusion h.2.1
    obtain ⟨cg, c3, hframe, -, -, hnodupC, hentry, _⟩ :=
      TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
        env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
        (Or.inr (Or.inr (Or.inl hfw2))) hgo hlift hle
    have hkept : c2.congestion.recovery = c.congestion.recovery := by
      have hc3 : c3.recovery = c.congestion.recovery := by
        have e := congrArg congestion.Congestion.recovery (hnodupC (fun _ _ => hnodup_cond)).1
        exact e.trans hframe.recovery_kept
      rcases hentry with ⟨same, -⟩ | ⟨r3, -, pre, entered, -⟩
      · rw [same]; exact hc3
      · exfalso
        have hlt := entered.2.2.1
        rw [pre.1, pre.2.1, hum] at hlt
        exact Nat.lt_irrefl _ hlt
    -- the ACK check: the ECN state
    obtain ⟨s1, s2, s3, ece, nsack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, ⟨-, e1iss⟩,
        hecev, hcall, hskip, hframe2, -, -, -, -, e2agr, stage, hkeep3, -⟩ :=
      TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
        (Or.inr (Or.inr (Or.inl hfw2))) hgo hlift hle
    obtain ⟨hcut2, hnocut2, hece2, hhold2, -, -⟩ :=
      TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece e1ecn e1tim e1cong e1una e1max
        e1fin e1now e1rtt e1iss hecev hcall hskip
    have h32 : s3 = s2 := stage.row_of_not fun atUna => by
      have flight : c.send.una.val < c.send.max.val := atUna.2.1
      rw [hum] at flight; exact Nat.lt_irrefl _ flight
    have hk : TcpLayerTopDataGeneralGoSameAckFields.EcnKeep s2 c2 := by
      rcases hkeep3 with (⟨k, -⟩ | k) | ⟨hcl, -⟩
      · rw [h32] at k; exact k
      · exfalso
        rw [h32] at k
        have h0 := k.2.2.2.1
        rw [hframe2.recovery_kept] at h0
        have h1 := k.2.2.2.2
        rw [hkept, h0] at h1
        cases h1
      · rw [hfw2] at hcl; cases hcl
    have hecn2 : c2.ecn = s2.ecn := hk.1
    have hagr2 : c2.agreed.ecn = c.agreed.ecn := by rw [hk.2.2]; exact e2agr
    have holdLater := (TcpLayerTopDataGeneralGoSameAckFields.same_ack_hold_later (runsLaw laws)
      env.sacked hlim env.cong (Or.inr (Or.inr (Or.inl hfw2))) hgo hlift hle
      (Or.inl (by rw [hfw2]; intro no; cases no))).1
    have hfl : arv.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
    -- the spec: SND.UNA kept
    have hss0 := hmatch0.snd_sync hft hiss_max
    have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
    have hnadv' : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
    have hnew_f : acksNew inc.agreed inc.proto x = false := by
      rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws) env
        hiss_some hseg hack hgo hlift]
      exact decide_eq_false hnadv'
    have hun : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        (sndState inc.agreed inc.proto).una := by
      have hlt_f : lt32 (sndState inc.agreed inc.proto).una
          (sndState inc.agreed (inc.proto ++ [.received x])).una = false := hnew_f
      have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
        hiss_some).1
      rw [h1] at hlt_f ⊢
      cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
          le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
      | false => rfl
      | true =>
        simp only [hc, ↓reduceIte] at hlt_f
        have hlt_t := (Bool.and_eq_true_iff.mp hc).1
        rw [hlt_t] at hlt_f; cases hlt_f
    -- the row: SND.UNA kept (SND.UNA = SND.MAX before and after), the agreement
    have huna' : c'.send.una = c.send.una := by rw [hum', g_max, ← hum]
    have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c := by
      rw [hagr2]; unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
    have hon2 : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [hagr2]
    have hact : x.d.action = .process := rfl
    have hes_eq : es = TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (fun n => Entry.report x.t (.urgent n)) ++ rs :=
      burstEs_urg_eq _ _ _
    rw [hes_eq]
    -- `hquietRed`: a `<FIN>` takes no duplicate step and SND.UNA = SND.MAX no SACK entry, so
    -- without a cut the ACK check keeps cwnd (`same_ack_handle_ece_cong`), as does the tail
    have hcwK : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
        c'.congestion.cwnd = c.congestion.cwnd := by
      intro hnc
      have h2c := TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece_cong e1ecn e1cong
        e1una e1max e1fin e1iss hecev hcall hskip hnc
      have hc23 : c2.congestion = s3.congestion := by
        rcases hkeep3 with (⟨-, hc⟩ | k) | ⟨hcl, -⟩
        · exact hc
        · exfalso
          rw [h32] at k
          have h0 := k.2.2.2.1
          rw [hframe2.recovery_kept] at h0
          have h1 := k.2.2.2.2
          rw [hkept, h0] at h1
          cases h1
        · rw [hfw2] at hcl; cases hcl
      rw [htk.congestion, hc23, h32, h2c]
    have hcongL : ∀ pc, congestionNow (entries inc.log) = some pc →
        pc.cwnd = c.congestion.cwnd.val := by
      intro pc hpc
      obtain ⟨⟨c0, h0, hcw, -⟩, -⟩ := hmatch0.cong_sync hft hestL
      rw [h0] at hpc
      cases hpc
      exact hcw
    -- the marker's facts (clause 11): a cut's marker is the data end, past ISS
    have hmk := quiet_marker_facts (c' := c') (t := c.now.val)
      (u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (f := x.seg.header.flags) hfl
      (peerFin_iss_lt_dataEnd env hmatch0 (Or.inr (Or.inr (Or.inl hfw2))) hrec.records.2.1.fin_past_iss
        (open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.records.2.1.recv_fin_state env.state))
      (fun hc => by rw [tc2, hecn2, (hcut2 hc).2])
    refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open (rs := TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (fun n => Entry.report x.t (.urgent n)) ++ rs)
      (x := x)
      hmatch0 hft (by rw [hfw2]; intro h; cases h) (fun h => by rw [hestL] at h; cases h)
      (fun _ => hready) hact hsyn hun rfl
      (TcpLayerTopDataGeneralGoSameAckReact.urgent_quiet_entries x.t (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) _
        (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val _))
      g_agr huna' g_max hfin' hiss_max ?_ hrb.ecn_off_quiet ?_
      (fun h => by rw [tc3, hecn2]; exact hhold2 h) ?_ (fun hntw => absurd htw_st hntw)
      g_iss (by rw [htw_st]; intro h; cases h) hmk.1
      (fun hp he ho hne => (TcpLayerTopDataGeneralGoSameAckFields.eceGuard_iff_of_ne hne).mp
        (hmk.2 hp he ho))
      (fun e => absurd e (by omega))
      (fun hp _ => TcpLayerTopDataGeneralGoSameAckFields.quietReaction_quietRed (u := (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)) rfl
        hcongL (fun hd hlt => absurd hlt (by
          rw [hcwK (of_decide_eq_false hd)]; exact Nat.lt_irrefl _)) hp)
    · -- ECN-Echo owed (RFC 3168 section 6.1.3)
      rw [tc4, hcex, hon2, hb, hecn2, hece2, ← hfl]
      try rfl
    · by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
      · -- a `handle_ece` cut: the congestion record and `cwndReduced` (RFC 3168 section 6.1.2)
        right
        obtain ⟨hcw2, hru2⟩ := hcut2 hc
        have hru' : c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send := by
          rw [tc2, hecn2, hru2]
        have hne : ¬ (c'.congestion.cwnd = c.congestion.cwnd ∧
            c'.congestion.ssthresh = c.congestion.ssthresh ∧
            c'.ecn.reduced_until = c.ecn.reduced_until) := by
          rintro ⟨-, -, hru⟩
          apply hc.2
          right; right
          rw [← hru, hru']
        have hece : x.seg.header.flags.ece = true := by
          have hb0 := hc.1
          unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock at hb0
          simp only [Bool.and_eq_true] at hb0
          show arv.segment.header.flags.ece = true
          rw [hfl, ← TcpLayerTopDataGeneralGoSameAckFields.ece_bit]; exact hb0.2
        have hmk : ecnMayMark (proj (entries inc.log)) = true := hrb.ecn_may_mark hc
        refine ⟨TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (fun n => Entry.report x.t (.urgent n)) ++
          [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩], x.t, ?_, by rw [tc1, hecn2]; exact hcw2,
          by rw [hru']; exact TcpLayerTier1.eceDataEnd_le_max c.send, ?_⟩
        · show TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (fun n => Entry.report x.t (.urgent n)) ++ TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
            (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) = _
          unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
          simp only [hne, ↓reduceIte, decide_eq_true hc, List.append_assoc]
          rfl
        · unfold congestionSignal
          rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl
            (fun e he => by
              rcases List.mem_append.mp he with h | h
              · obtain ⟨n, rfl⟩ := mem_optEntry_urgent h
                rfl
              · rw [List.mem_singleton] at h; rw [h]; rfl)]
          simp [hact, hece, hmk]
      · -- no cut: CWR debt and the marker kept, no `cwndReduced`
        left
        have hn := hnocut2 hc
        refine ⟨?_, by rw [tc1, hecn2, hn.1], by rw [tc2, hecn2, hn.1]⟩
        show proj (TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (fun n => Entry.report x.t (.urgent n)) ++ TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))) = []
        rw [TcpProtoSpec.SendStream.proj_append, proj_optEntry_urgent, List.nil_append]
        unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
        rw [decide_eq_false hc]
        split <;> rfl
    · -- TIME-WAIT turns the retransmission timer off (`seq.FAR`)
      intro held
      rw [htw_ent.retransmit, htail, TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end]
      exact ⟨(Nat.min_le_left _ _).trans (TcpLayerTopInv.le_far _), (holdLater held).2⟩
  -- The urgent report of the run (any URG): `peerFin_in_order_urgent`.
  obtain ⟨hurgOk, hurgNew, -, -⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent
    (bts := bts) hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh hnoKept hseg hrst hsyn hack hfin hverd
    hbytes hchecks hgo hrun htaken (arv.ce && ecnOn c) [] none
  have hmatch' := peerFin_rowMatchesInc_arm (shiftOff := hrec.records.2.1.shift_off) (hbare := TcpLayerGoReply.emptyOutside_fin hfin)
      (hsc := by
      -- `stream_closed`: the same-ACK quiet reaction (nothing outstanding: no SACK entry)
      dsimp only
      have hntw : c.state ≠ .TimeWait := by rw [hfw2]; intro h0; cases h0
      have hncl : c.state ≠ .Closing := by rw [hfw2]; intro h0; cases h0
      have hnss : c.state ≠ .SynSent := by rw [hfw2]; intro h0; cases h0
      have hack_le' : ack.val ≤ c.send.max.val := by
        have := Nat.le_of_not_lt hnadv; have := env.una_le_max; omega
      obtain ⟨ack0, hlift0, hlo0, -⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
      rw [hlift] at hlift0
      have hlo1 : c.send.una.val - c.send.max_window.val ≤ ack.val := by
        rw [TcpLayerArrive.ok_inj hlift0]; exact hlo0
      have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift hgo).recv_kept
      exact TcpLayerTopStreamClosedPeerFin.sc_nonAdv_quiet
        (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none) env hmatch0
        hrec.records.2.1 hft hntw hncl hnss hestL hiu hseg
        (Or.inr (TcpLayerTopStreamClosedPeerFin.fin_u8_of hseg hfin)) hgo hlift hnadv
        (TcpLayerTopStreamClosedPeerFin.noEnt_of_una_max env hrec.records.2.1 hft
          (congrArg UScalar.val hum) hgo hlift hnadv)
        htk.congestion
        (TcpLayerTopStreamClosedPeerFin.ru_of_tail (peerFin_tail_ecn env hseg hrst hsyn hack hverd
          hchecks hgo hrun (by rw [hrecv2]; exact env.next_lim)
          (by rw [← htk.reopen]; exact hftw))) _ _) (r := r_evs) (hrecv_move := ⟨hnext_ge_in, hedge_in⟩) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hactOk hgo htk
    arv.ce (fun h0 => h0) (fun h0 _ _ => h0) none
    (fun _ h => by cases h) hrq
    (peerFin_crossingAckCompatible_of_not_finWait1 (mem := mem) (laws := laws) hRows hslot hopen
      (by rw [hfw2]; intro h; cases h) hmatch0 env offers)
    hurgOk hurgNew
    hreact_full hrs hstep hst'3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set g_has g_lastw
    hnag' hop' htos' hhop' hkam' hutm' hunack_le
    (peerFin_ackArm_of_tw (fun _ => htw_ent.ack) hack_arm) (fun _ => htw_ent.retransmit) htw_kao'
    (fun _ => hum') (fun hcl => by rw [htw_st] at hcl; cases hcl)
    (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun _ _ => burst_single (Or.inl ⟨rfl, quietReaction_single _ _ _ _⟩))
    (fun hui _ => by
      rcases (hRows.syn_una_iss_sync at_ c hslot (by rw [hfw2]; trivial)).2 hui with s | s | s | s <;>
        rw [hfw2] at s <;> cases s)
  have hearly_rows := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_early_rows hRows hslot hmatch0 env (Or.inr (Or.inr hfw2))
    hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hgo hrun htaken
  have htw_ex : c'.state = .TimeWait →
      c'.timers.time_wait.val =
        min (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.incarnation.tw_at_far =
        decide (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
    intro _
    have htw_cw : TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopCloseArriveClosingGoTimers.twAnchor_cwnd inc.agreed (inc.proto ++ [.received x])
        (proj es) (cwndOnly_proj hes)
    have hagr_inc' : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
    rw [hagr_inc', proto_procInc, htw_cw]
    exact htw_ex0
  refine ⟨?_, hrtoEst',
    (fun t y h => False.elim (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y h))⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    hst'3 hack_owed' howes' hcms' hrep' hring_in
    hearly_cap_in hearly_runs_in hirs_in hedge_in hnext_ge_in
    hnext_le_in
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [htw_st] at h <;> cases h),
      (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl htw_ex
    (fun hntw => absurd htw_st hntw) hut_v hidle_pos hidle_ex hwake_eq hftw hkam_wf hutm_wf
    hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch' (EcnHoldClock.of_time_wait htw_st)
    (fun hntw => absurd htw_st hntw)

end PerSlice

#print axioms peerFin_finWait2_procRowOk

end TcpLayerTopCloseArrivePeerFinResidual
