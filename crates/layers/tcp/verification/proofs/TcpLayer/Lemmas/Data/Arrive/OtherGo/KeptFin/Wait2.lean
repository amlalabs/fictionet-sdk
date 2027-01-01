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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BareFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.LeafFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinProcRowOkOfMatch
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRowMatchesIncOfAckTimer
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstQuietCutStepAndLatch
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Kept.Quiet.KeptUrgAckTail
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Sync.KeptJoinStateSyncFwOpen
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Timers.KeptJoinRingFw
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Timers.KeptJoinTimersFw
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Ts
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.DataQuietGoPlusStepOfArms
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.General.Go.Bare
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.KeptJoinFw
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
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncSliceThird
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Host.TakeGeneralGoSameAckQuiet
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.PeerFin.ScPinAdv
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.OpenBranch.Forgotten

/-! # FIN-WAIT-2 text that reaches a retained FIN (`TcpLayerTopDataArriveOtherGoKeptFinWait2`)

RFC 9293 section 3.10.7.4. A FIN-WAIT-2 row holding the peer's FIN above RCV.NXT
(`TcpLayerArrive.KeptFin`) takes in-order text that reaches the FIN's backing run. On FIN-WAIT-2
SND.UNA = SND.MAX (`finWait2_una_eq_max`), so the ACK acknowledges nothing new (fifth check), the
ACK check keeps the recovery state (`no_nonadv_entry_of_una_eq_max`) and the row stays in
FIN-WAIT-2 through it. The text stage takes the FIN (eighth check, "FIN-WAIT-2 STATE: Enter the
TIME-WAIT state. Start the time-wait timer, turn off the other timers"), so the row moves to
TIME-WAIT (`KeptFinWaitMove`, `kept_join_step_fw`); the delayed-ACK timer may be armed after the
move by `text_taken` (native test `text_joining_a_kept_fin_in_fin_wait_arms_the_ack_timer_in_time_wait`),
so the row match goes through `peerFin_rowMatchesInc_of_ackTimer`.

The same-ACK reaction and `ecn_sync` lemmas read the row after the text stage only through its
send, congestion, agreement and ECN state, and its retransmission timer outside TIME-WAIT. They
are applied to that row with the ACK check's retransmission timer (`withRetransmit`), which agrees
with it on everything else they read.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerTopDataArriveQuietResidual (OtherGoKeptStepOf other_go_procOut_of_procRowOk
  KeptJoinFw2Slice OtherGoKeptJoinFw2Step)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc_entries)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep peerFin_bare_snd_sync peerFin_go_acks_new
  rxUrgentOffset_none_of_no_urg)
open TcpLayerTopCloseArrivePeerFinResidual
open TcpLayerTopCloseArriveFinStep (StateSyncAt)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataGeneralGoTakesText (TakesText TextAckKept finAckedBy ackedState
  takesText_recv_fin textAckKept_of_not_advancing close_fin_flight)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove OurFinAcked)
open TcpLayerTopDataArriveOtherGoKeptFinWait (KeptJoinTextFw kept_join_step_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitSync (ack_go_fin_una kept_join_recv_fw_open
  kept_join_state_sync_fw_open)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTimers (kept_join_timers_fw kept_join_ring_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTs (kept_join_ts_sync_fw)
open TcpLayerTopDataArriveOtherGoKeptQuiet (kept_quiet_adv_reaction_ok)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFinWait2

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Row `c` with retransmission timer `t`, everything else kept. -/
def withRetransmit (c : conn.Conn Bf Rn) (t : U64) : conn.Conn Bf Rn :=
  { c with incarnation := { c.incarnation with
      timers := { c.incarnation.timers with retransmit := t } } }

/-- **`ecn_sync` into TIME-WAIT from the same row with another retransmission timer**: in
TIME-WAIT the only clause that reads the timer (the ECN-Echo hold, guarded by `≠ TIME-WAIT`) says
nothing. -/
theorem ecn_sync_of_withRetransmit {bR : core.convert.AsRef Bf (Slice U8)}
    {bM : core.convert.AsMut Bf (Slice U8)} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c' : conn.Conn Bf Rn} {inc : Inc Msg} {t : U64}
    (htw : c'.state = .TimeWait)
    (h : TcpLayerTopFrame.Fld.ecn_sync.holds deviceMtu lwB lwE l nm (withRetransmit c' t) inc) :
    TcpLayerTopFrame.Fld.ecn_sync.holds deviceMtu lwB lwE l nm c' inc := by
  intro hf
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -, e9, e10, e11⟩ := h hf
  exact ⟨e1, e2, e3, e4, e5, e6, e7, fun hne => absurd htw hne, e9, e10, e11⟩

theorem fw2_kept_join_procRowOk
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (_htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hbts : bts = tcpOcts bytes.val)
    (hfw2 : c.state = .FinWait2) (htext : KeptJoinTextFw laws c arv sg)
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hurg_ok : ∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
      (entries inc.log) (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none) m none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false (inc.own.any Ev.isRebuilt)) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] none
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    let es := burstEs x.t none u none false ++ rs
    let rest := advRest (slotRecordId at_ c) x.t none u none false rs
    c'.state = .TimeWait ∧
    ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val none u none false) rs ∧
    ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) ∧
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
  subst hbts
  intro x rs u es rest
  have htext' := htext
  obtain ⟨-, hkept, hverd, position, textPosition, -, -, -, newText, -⟩ := htext'
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw2]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have ht : TakesText c.state := Or.inr (Or.inr hfw2)
  have hne : c.state ≠ .Established := by rw [hfw2]; intro h0; cases h0
  obtain ⟨hum, -, at0, hfin0, hat0_lt⟩ :=
    TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
  have hiu : c.send.iss.val < c.send.una.val :=
    TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen (by rw [hfw2]; intro h0; cases h0)
  obtain ⟨ackL, hliftL, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hliftL
  have hack_eq0 : ackL = ack := (TcpLayerArrive.ok_inj hliftL).symm
  rw [hack_eq0] at hlo hhi
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
  have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hnadv
  have hnoadv := TcpLayerTopCloseArrivePeerFinResidual.peerFin_noadv_of_le env hseg hlift hle
  have htext0 : sg.text ≠ 0#usize := by
    intro h0
    have : sg.text.val = 0 := by rw [h0]; rfl
    omega
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.records.2.1.recv_fin_state ht
  have hkf1 : TextAckKept c sg :=
    textAckKept_of_not_advancing hR hRows hslot hcs_nm hmatch0 (fun a ha => by
      rw [hlift] at ha
      obtain rfl := TcpLayerArrive.ok_inj ha
      exact hnadv)
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs hle' => by
    rw [hfin0] at hs; cases hs; omega
  have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
    rw [hrr] at h; cases h
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hverd
  obtain ⟨htk, hmove, hack_owed', hrfin', hnext', hearly0, hedge', hirs', hrepU, hnow',
    hun_lo, hun_hi, -, -, -, -, -, -, -, hrows'⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
  obtain ⟨fin2, una2, st2⟩ := ack_go_fin_una (laws := laws) env ht hgo hlift
  have hc2fw2 : c2.state = .FinWait2 := by rw [st2, hkf1.state_same hlift hnadv, hfw2]
  have htw_st : c'.state = .TimeWait := by
    rcases hmove with ⟨e, -⟩ | ⟨-, e, -⟩
    · rw [hc2fw2] at e; cases e
    · exact e
  have hntw0 : c.state ≠ .TimeWait := by rw [hfw2]; intro h0; cases h0
  have hclose : c'.reports.close = c.reports.close := by
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [hrepU.2 hn]
    · rw [(hrepU.1 hn).1]
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  obtain ⟨hcms', howes', hgen, -, htw_t, -, hackt_k, hrto_fl, hpers_fl,
    hut_v, hidle_pos, hidle_ex, hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi,
    hkaf, hus, hos, hlh, hps, hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos',
    hhop', hkam', hutm', hkao', hon_pr, hpa_eq, hpr_off_eq, hout_since⟩ :=
    kept_join_timers_fw hRows hNB hslot hcs_nm hmatch0 env hseg hrst hsyn hack hfin hgo hrun hbytes
      hkf1 hrfin htext (fun _ => hum)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot)
  obtain ⟨htw_rt, -, -, htw_tw, -, -, htw_far⟩ := htw_t htw_st
  have hesE : ∀ e ∈ es, ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t none u none false (fun e he =>
      TcpLayerTopDataGeneralGoSameAckReact.quietReact_reaction
        (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  obtain ⟨hrq, hrecv'⟩ := kept_join_recv_fw_open (l := l) (bts := tcpOcts bytes.val) (m := m)
    (rest := rest) (es := es) (ceHonored := ce && ecnOn c) (samp := none)
    (hRows := hRows) (hslot := hslot) (hmatch0 := hmatch0) (env := env) (hseg := hseg)
    (hbytes := hbytes) (hdata := hdata) (hrst := hrst) (hsyn := hsyn) (hack := hack) (hfin := hfin)
    (hgo := hgo) (hrun := hrun) (hkf1 := hkf1) (hrfin := hrfin) (hes := hesE) (hslice := htext)
  have hpeer : (peerFinSeq inc.agreed (inc.proto ++ [.received x])).isSome = true := by
    obtain ⟨-, r1, -⟩ := kept_join_recv_fw_open (l := l) (bts := tcpOcts bytes.val) (m := m)
      (rest := rest) (es := []) (ceHonored := ce && ecnOn c) (samp := none)
      (hRows := hRows) (hslot := hslot) (hmatch0 := hmatch0) (env := env) (hseg := hseg)
      (hbytes := hbytes) (hdata := hdata) (hrst := hrst) (hsyn := hsyn) (hack := hack) (hfin := hfin)
      (hgo := hgo) (hrun := hrun) (hkf1 := hkf1) (hrfin := hrfin) (hes := fun _ h => by cases h)
      (hslice := htext)
    obtain ⟨_, -, -, -, -, hpf, -⟩ := r1 (by rw [htw_st]; trivial) (by rw [htw_st]; intro h; cases h)
    have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
      rw [proto_procInc inc x m []]; exact List.append_nil _
    rw [hp1, hrfin'] at hpf
    exact hpf
  obtain ⟨-, hst_sync, finC'⟩ := kept_join_state_sync_fw_open (bts := tcpOcts bytes.val) (ack := ack)
    (hR := hR) (hRows := hRows) (hslot := hslot) (hcs_nm := hcs_nm) (hmatch0 := hmatch0) (env := env)
    (hseg := hseg) (hbytes := hbytes) (hrst := hrst) (hsyn := hsyn) (hack := hack) (hfin := hfin)
    (hgo := hgo) (hrun := hrun) (hlift := hlift) (hkf1 := hkf1) (hrfin := hrfin) (hslice := htext)
    (ceHonored := ce && ecnOn c) (samp := none) (hpeer := hpeer)
  have hts' := kept_join_ts_sync_fw (l' := l ++ (procEv (slotRecordId at_ c) inc.pair x m :: rest))
    (nm' := slotRecordId at_ c) (bts := tcpOcts bytes.val) (m := m) (es := es)
    hRows hslot hmatch0 env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
    (ce && ecnOn c) [] none hesE
  have hring' := kept_join_ring_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1
    hrfin htext
  -- the ACK check's row and the receive tail's ECN steps
  have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
    (hRows.cold_mask_sound _ _ hslot) hlift hgo).recv_kept
  have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
  have tecn := peerFin_tail_ecn env hseg hrst hsyn hack hverd hpass hgo hrun
    (by rw [hrecv2]; exact env.next_lim) hfromtw2
  have est2 : c2.state = c.state := hc2fw2.trans hfw2.symm
  have hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) :=
    fun _ hq => htext0 hq.1
  -- the ACK check keeps the recovery state: nothing in flight (SND.UNA = SND.MAX)
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hrecKept : c2.congestion.recovery = c.congestion.recovery := by
    obtain ⟨cg, c3, hframe, -, -, hnodup, hentry, _⟩ :=
      TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
        env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
        (Or.inr (Or.inr (Or.inl hfw2))) hgo hlift hle
    have hc3 : c3.recovery = c.congestion.recovery := by
      have e := congrArg congestion.Congestion.recovery (hnodup (fun _ _ h0 => htext0 h0.1)).1
      exact e.trans hframe.recovery_kept
    rcases hentry with ⟨same, -⟩ | ⟨r3, -, pre, entered, -⟩
    · rw [same]; exact hc3
    · exfalso
      have hlt := entered.2.2.1
      rw [pre.1, pre.2.1, hum] at hlt
      exact Nat.lt_irrefl _ hlt
  -- the reaction: the quiet one, with or without an ECN-Echo cut, read on the row with the ACK
  -- check's retransmission timer
  obtain ⟨hstep0, hlatch0⟩ :
      (∀ q (optUrg : Option Nat),
        ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
          (entries inc.log ++
            Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
              (ce && ecnOn c) q none) m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
          rs) ∧
      (∀ q, rs ≠ [] →
        fastRetransmitRecord inc.agreed (entries inc.log ++
          [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)
            m]) = true →
        c.congestion.recovery = .Fast) := by
    by_cases hcut : eceCut c sg
    · exact TcpLayerTopDataArriveOtherGoEceCut.quiet_cut_step_and_latch_tail (m := m) (bytes := bytes)
        (c' := withRetransmit c' c2.timers.retransmit)
        hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr ht hkf1 hiu hrfin hsyn hack
        hnoadv hgo htk.send htk.congestion htk.agreed tecn rfl est2 (fun h ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩) hrecKept hcut
    · exact TcpLayerTopDataArriveQuietResidual.est_same_ack_quiet_step_and_latch_of_no_eceCut_tail
        (m := m) (bytes := bytes) (c' := withRetransmit c' c2.timers.retransmit)
        hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr ht
        hkf1 hsyn hack hnoadv hgo htk.send htk.congestion htk.agreed tecn rfl est2 (fun h _ ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩)
        hrecKept hcut
  have hstep : ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val none u none false) rs := by
    have hb : burstEs c.now.val none u none false =
        TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report c.now.val (Report.urgent n)) := by
      show [] ++ _ ++ [] ++ [] = _
      simp
    rw [hb]; exact @hstep0 [] u
  refine ⟨htw_st, hstep, ?_⟩
  -- the reactions
  have hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val := fun e he =>
    ⟨TcpLayerTopDataGeneralGoSameAckReact.quietReact_reaction
        (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he),
      TcpLayerTopDataGeneralGoSameAckFields.quietReaction_time c c' c.now.val (decide (eceCut c sg)) e he⟩
  have hrs_nortt : ∀ e ∈ rs, e.isRtt = false := by
    intro e he
    rcases TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he with
      ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hes : ∀ e ∈ es, ReactEntry e := hesE
  have hes_nortt : ∀ e ∈ es, e.isRtt = false := burstEs_nortt hrs_nortt
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hready : established inc.agreed (inc.proto ++ [.received x]) = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto x hsyn hestL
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
      ht hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  obtain ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩ := peerFin_nonAdv_rto_last_karn_urgent
    (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (m := m) (bts := tcpOcts bytes.val) hRows hslot
    hopen hmatch0 env hseg hack (Or.inr htext0) hgo htk hlift hnadv hiss_max hestL hready hes
    hes_nortt hrec.records.1.rto_est_sync
  have hpr_off := peerFin_hpr_off hRows hslot hft hrec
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
      (TcpLayerTopDataGeneralGo.go_forgets_keep_alive hseg hrst hsyn hack hpass hgo hrun)
      (fun hntw => absurd htw_st hntw)
  have howed' : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    peerFin_bare_owed_sync hmatch0 env hft hgo htk
      (fun h => by
        have o_un := ((hRows.slot_wf at_ c hslot).connected hft).una_le_next
        have := congrArg UScalar.val h; omega)
      rfl hverd hes hack_owed'
      (by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega)
      (by rw [hnext']; have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2; omega)
      hedge'
  -- nothing in flight after the step: the retransmission clauses say nothing
  have hretrans' : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) :=
    fun _ hlt => by rw [hum'] at hlt; omega
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) :=
    fun _ _ hlt => by rw [hum'] at hlt; omega
  -- `cong_sync` and `ecn_sync`: the same-ACK row lemmas over the receive tail
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now)
    (bts := tcpOcts bytes.val) (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen)
    hcs_nm hmatch0 hrec hnet hsyn
  have hsent : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, oldRound, sameRound⟩ :=
      TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
        env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
        (Nat.le_of_lt env.max_lim) (Or.inr (Or.inr (Or.inl hfw2))) hgo hlift hle
    by_cases hold : ack.val < c.send.una.val
    · exact oldRound hold
    · have hackEq : ack = c.send.una := UScalar.eq_of_val_eq (by omega)
      exact sameRound.1 hackEq hrecKept (hmatch0.repair_sack_sync hft)
  have hes_u : es = TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (Report.urgent n)) ++
      rs := by
    show ([] ++ TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (Report.urgent n)) ++
      [] ++ []) ++ rs = _
    rw [List.nil_append, List.append_nil, List.append_nil]
  have hcong' : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rw [hes_u]
    exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice_tail (u := u) (x := x) (m := m)
      (bufLaw laws)
      (runsLaw laws) env hmatch0 hseg hsyn hack hgo ht htk.send htk.congestion htk.ends
      htk.send_cold htk.agreed htk.has_rx_ack_window htk.last_rx_ack_window hiu rfl hnoadv (fun h ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩)
      hrecKept hsent (decide (eceCut c sg)) (fun hne hfr => hlatch0 _ hne hfr)
  have hsfin : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      c.send.iss.val < at'.val ∧ at'.val < c.send.max.val := hrec.records.2.1.fin_past_iss hft
  have hecn' : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have h0 := TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_quiet_tail (u := u)
      (c' := withRetransmit c' c2.timers.retransmit)
      (hsyn' := by show c'.state ≠ _; rw [htw_st]; intro h; cases h) (hsfin := hsfin)
      (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (bufLaw laws) (runsLaw laws)
      env hmatch0
      hseg hsyn hgo ht hkf1 hnoadv htk.send htk.agreed tecn rfl est2 hiu rfl rfl rfl hready
      hrb.ecn_off_quiet (fun _ first => htext0 first.1) (fun hc => TcpLayerTopEceCutReaction.eceCut_mayMark hrec.records.2.1 hft
        (by rw [hfw2]; intro h0; cases h0)
        (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv (by rw [hfw2]; intro h0; cases h0))
        rfl hc) hrecKept
      htk.congestion (hrec.records.2.1.cwnd_le_largest hft).1
    rw [hes_u]
    exact ecn_sync_of_withRetransmit htw_st h0
  have hmatch' := peerFin_rowMatchesInc_of_ackTimer (hoff := hrec.records.2.1.shift_off)
      (hbare := TcpLayerGoReply.emptyOutside_accept hverd)
      (hsc := by
      -- `stream_closed`: the same-ACK quiet reaction (`sc_nonAdv_quiet`)
      dsimp only
      have hntw0 : c.state ≠ .TimeWait := by rw [hfw2]; intro h0; cases h0
      have hncl0 : c.state ≠ .Closing := by rw [hfw2]; intro h0; cases h0
      have hnss0 : c.state ≠ .SynSent := by rw [hfw2]; intro h0; cases h0
      refine TcpLayerTopStreamClosedPeerFin.sc_nonAdv_quiet env hmatch0 hrec.records.2.1 hft hntw0 hncl0
        hnss0 hestL hiu ?_ (Or.inl htext0) hgo hlift hnadv
        (TcpLayerTopStreamClosedPeerFin.noEnt_of_kept hrec.records.2.1 hft hrecKept hle) htk.congestion
        (TcpLayerTopStreamClosedPeerFin.ru_of_tail tecn) _ _
      exact hseg) (r := r_evs) (hrecv_move := ⟨by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega, hedge'⟩) hrel hR hRows hslot hopen hcs_nm
    hmatch0 env hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hact hgo
    htk ce hce (fun h _ hon => hce_back h hon) none (fun _ h => by cases h)
    hrq (TcpLayerTopCloseArrivePeerFinInputs.peerFin_crossingAckCompatible (mem := mem) (laws := laws) hRows hslot hopen hmatch0 env
      (hmatch0.crossing_offers hft)
      (fun _ hu => absurd (congrArg UScalar.val hu) (by omega)))
    hurg_ok hurg_new
    hreact hrs hstep (Or.inr (Or.inr htw_st)) hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set
    g_has g_lastw hnag' hop' htos' hhop' hkam' hutm' ⟨hun_lo, hun_hi⟩
    (fun _ => hackt_k) (fun _ => htw_rt) (fun _ => hkao') (fun _ => hum')
    (fun hcl => by rw [htw_st] at hcl; cases hcl)
    (fun hui' => by
      exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv'
    hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun _ _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inl ⟨rfl, TcpLayerTopCloseArrivePeerFinResidual.quietReaction_single _ _ _ _⟩))
    (fun hui _ => absurd (congrArg UScalar.val hui) (by omega))
  have hearly_cap : ((runsLaw laws).view c'.early.rows).length = (config.places (slotRecordId at_ c)).early_runs.val := by
    have w_rc := (hRows.slot_wf at_ c hslot).early_rows
    rw [hrows']; exact w_rc
  have hearly_runs : TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (c'.recv_buffer.size.val - c'.recv_buffer.len.val))) :=
    ⟨by rw [hearly0]; exact Nat.zero_le _,
      by simp [TcpLayerSackInv.boardOf, hearly0, TcpProtoSpec.SackRecovery.Apart],
      fun _ hx => by simp [TcpLayerSackInv.boardOf, hearly0] at hx⟩
  -- the time-wait timer: started on entering TIME-WAIT at this receive (`twAnchor`)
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
    have hpre : timeWait inc.agreed inc.proto = false := by
      have h0 := (hmatch0.state_sync hft).1
      rw [hfw2] at h0
      exact h0
    have hpost : timeWait inc.agreed (inc.proto ++ [.received x]) = true := by
      have h0 := hst_sync.1
      rw [htw_st] at h0
      exact h0
    have hanchor : TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x]) = c.now.val :=
      TcpLayerTopCloseArriveRfc.twAnchor_snoc_received_enter inc.agreed inc.proto x hpre hpost
    have hagr_inc' : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
    rw [hagr_inc', proto_procInc, htw_cw, hanchor]
    exact ⟨htw_tw, htw_far⟩
  refine ⟨?_, hrtoEst'⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    (Or.inr (Or.inr htw_st)) hack_owed' howes' hcms' hclose hring' hearly_cap hearly_runs hirs' hedge'
    (by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega)
    (by rw [hnext']; have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2; omega)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [htw_st] at h <;> cases h),
      (fun hui' => by
        exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl htw_ex
    (fun hntw => absurd htw_st hntw) hut_v hidle_pos ⟨hidle_ex.1, hidle_ex.2.1, hidle_ex.2.2.1, hidle_ex.2.2.2,
      KaOwedDue.of_no hkao'⟩ hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (EcnHoldClock.of_time_wait htw_st)
    (fun hntw => absurd htw_st hntw)

/-- **The FIN-WAIT-2 kept-join arm of `other_go`** (`KeptJoinFw2Slice`): the `ProcOut` of the
receive, from `kept_quiet_adv_reaction_ok`, `fw2_kept_join_procRowOk` and
`other_go_procOut_of_procRowOk`: no queued position, the urgent report `urgentReport c c' sg`
(RFC 9293 section 3.10.7.4, sixth check; none when URG is clear), the row in TIME-WAIT. -/
theorem otherGoKeptJoinFw2_kept :
    OtherGoKeptStepOf cookieKey deviceMtu @KeptJoinFw2Slice (fun _ _ => TcpLayerTopDataArriveQuietResidual.KeptFinStepOk) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hslice
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfinOk hingress hact hgo hrun
    hlift _ hclk _ _ _ _ _ _ _ _ _ _ _ _
  have hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment := hfinOk
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hfw2 : c.state = .FinWait2 := hslice.1
  have hopen0 : IsOpenDataState c.state := by simp [IsOpenDataState, hfw2]
  have hiu : c.send.iss.val < c.send.una.val :=
    TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen0 (by rw [hfw2]; intro h0; cases h0)
  have hnadv : ¬ c.send.una.val < ack.val := by
    obtain ⟨hum, -⟩ :=
      TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
    obtain ⟨ackL, hliftL, -, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hliftL
    rw [TcpLayerArrive.ok_inj hliftL, hum]
    omega
  have hs0 : sampOf (runsLaw laws) c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
  have hr0 : rttOf (runsLaw laws) c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
  have hopen : IsOpenDataState c.state := hopen0
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
  have hreact := TcpLayerTopDataArriveOtherGoKeptQuiet.advReactionOk_urg_of_noCong u
    (kept_quiet_adv_reaction_ok (config := config.places (slotRecordId at_ c)) (key := key) (net := net)
      (bts := bts) (m := m) (ce := ce) (tv := tv) hmatch0 env hft hiss_max hseg hack hgo hlift hnadv)
  have hreactN := TcpLayerTopDataArriveOtherGoKeptQuiet.advReactionOk_urg_of_noCong u
    (peerFin_nonAdv_advReactionOk (config := config.places (slotRecordId at_ c)) (key := key) (net := net) (bts := bts) (m := m)
      (ceHon := ce && ecnOn c) (q := []) hmatch0 env hft hiss_max hseg hack hgo hlift hnadv)
  have htext : KeptJoinTextFw laws c arv sg := hslice.2
  have ht : TakesText c.state := Or.inr (Or.inr hfw2)
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.records.2.1.recv_fin_state ht
  have hkf1 : TextAckKept c sg :=
    textAckKept_of_not_advancing hR hRows hslot hcs_nm hmatch0 (fun a ha => by
      rw [hlift] at ha
      obtain rfl := TcpLayerArrive.ok_inj ha
      exact hnadv)
  obtain ⟨-, -, -, -, -, -, -, -, hrepU, -⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hlog : ∀ samp,
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      (∀ n, u = some n →
        phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
        (peerFinSeq inc.agreed inc.proto).isNone = true ∧
        ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
          (receivedStream (entries inc.log)).length < uOff ∧
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true ∧
          n = uOff - (receivedStream (entries inc.log)).length) ∧
      (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
        (peerFinSeq inc.agreed inc.proto).isNone = true →
        ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
          (receivedStream (entries inc.log)).length < uOff →
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true →
          ∃ n, u = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) := by
    intro samp x
    have hready : established inc.agreed (inc.proto ++ [.received x]) = true :=
      TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto x hsyn hestL
    exact TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
      (x := x) hmatch0.butKarn hft (by rw [hfw2]; intro h0; cases h0) (by rw [env.phase]; intro h0; cases h0)
      hrfin hseg (phase_synchronized_of_established hready) rfl (fun ht => (hrepU.1 ht).2)
  have hsome : ∀ n, u = some n → TcpLayerTopDataGeneralGo.UrgentSet c.reports c'.reports n := by
    intro n hn0
    have hn : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n := hn0
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at hn
    cases ht : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [ht] at hn; cases hn
    · simp only [ht, ↓reduceIte, Option.some.injEq] at hn
      obtain ⟨e1, -⟩ := hrepU.1 ht
      exact TcpLayerTopDataGeneralGo.UrgentSet.of_reports e1 hn
  have hnone' : u = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c := by
    intro hn0
    have hn : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none := hn0
    have hrep' : c'.reports = c.reports := by
      unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at hn
      cases ht : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
      · exact hrepU.2 ht
      · simp only [ht, ↓reduceIte, reduceCtorEq] at hn
    unfold rowPendingReports; rw [hrep']; exact ⟨rfl, rfl⟩
  obtain ⟨hurgN_ok, hurgN_new⟩ := hlog none
  obtain ⟨hcl', hstep, hok, hestR⟩ := fw2_kept_join_procRowOk (s' := s') hrel hR hRows hNB
    hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
    hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hbts hfw2 htext hclk hurgN_ok hurgN_new
    hreactN
  obtain ⟨hurg_ok, hurg_new⟩ := hlog (sampOf (runsLaw laws) c sg.stamps ack tv)
  subst hbts
  exact ⟨ce && ecnOn c, [], sampOf (runsLaw laws) c sg.stamps ack tv, _, _, u,
    other_go_procOut_of_procRowOk (hloss := fun t y h => False.elim
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y h))
      [] u none false (quietReaction c c' c.now.val (decide (eceCut c sg)))
      hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg rfl hrep hdisc hce hce_back
      hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
      (fun _ hu => absurd (congrArg UScalar.val hu) (by omega))
      (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
      hurg_ok hurg_new
      hreact
      (fun e he => ⟨TcpLayerTopDataGeneralGoSameAckReact.quietReact_reaction
          (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he),
        TcpLayerTopDataGeneralGoSameAckFields.quietReaction_time c c' c.now.val (decide (eceCut c sg)) e he⟩)
      (by rw [hs0, hr0]; exact hstep)
      hnone' hsome (by rw [hs0, hr0]; exact hok) (by rw [hcl']; trivial)
      (by rw [hs0, hr0]; exact hestR)⟩


/-- `otherGoKeptJoinFw2_kept` for the `other_go` FIN premise (`FinOk`). -/
theorem otherGoKeptJoinFw2 : (OtherGoKeptJoinFw2Step cookieKey deviceMtu) :=
  (TcpLayerTopDataArriveQuietResidual.OtherGoKeptStepOf.of_keptStep otherGoKeptJoinFw2_kept)

#print axioms otherGoKeptJoinFw2

end TcpLayerTopDataArriveOtherGoKeptFinWait2

