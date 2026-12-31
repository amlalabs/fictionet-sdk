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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Entry
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.KeptJoin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstAdvCutReactionOk
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstQuietCutStepAndLatch
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Kept.Entry
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.EstAdvKeptJoinReactionOk
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.KeptJoinTimers
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Host.KeptJoin
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry.Step
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerTopDataArriveQuietResidual (KeptJoinQuietSlice KeptJoinUrgSlice OtherGoKeptStepOf
  KeptFinStepOk KeptJoinCase OtherGoKeptJoinStep otherGoKeptStepOf_or3)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc_entries)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep peerFin_una_ne_iss_of_not_finWait1
  peerFin_bare_snd_sync peerFin_go_acks_new peerFin_crossingAckCompatible_of_not_finWait1
  rxUrgentOffset_none_of_no_urg)
open TcpLayerTopCloseArrivePeerFinResidual
open TcpLayerTopCloseArriveFinStep (StateSyncAt)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! # Quiet ACKs and URG on text that reaches a retained FIN (`TcpLayerTopDataArriveOtherGoKeptQuiet`)

RFC 9293 section 3.10.7.4. The arms of
`TcpLayerTopDataArriveQuietResidual.dataQuietGoPlusStep_of_arms` where an
ESTABLISHED row holding the peer's FIN above RCV.NXT (`TcpLayerArrive.KeptFin`)
takes in-order text that reaches the FIN's backing run, besides the advancing
ACK of `TcpLayerTopDataArriveOtherGoKeptFin.otherGoKeptJoinAdv`:

* `KeptJoinQuietSlice` (arms B2b and B2c): SEG.ACK at or below SND.UNA, the
  ACK check keeping recovery and the episode's sent count, no ECN-Echo cut,
  URG clear; `otherGoKeptJoinQuiet` through
  `TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk` with the
  quiet reaction `quietReaction c c' c.now.val (decide (eceCut c sg))`:
  `kept_quiet_adv_reaction_ok` (no octet newly acknowledged),
  `kept_quiet_reaction_step` and `peerFin_est_kept_quiet_procRowOk`.
* `KeptJoinUrgSlice`: the same text with URG set; `otherGoKeptJoinUrg`.

`otherGoKeptJoinStep_holds` joins the three arms.
-/

/-- **The round's send count across a quiet ACK that keeps recovery**: SEG.ACK at or below
SND.UNA on an ESTABLISHED row, the ACK check keeping the recovery state, leaves the episode's sent
count as it was or, on a SACK row, zero when the round ends (`SackRoundRead`; `ep_round_check`):
`TcpLayerTopDataGeneralGoReactCong.same_ack_congestion`. -/
theorem quiet_sackRoundRead {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {l : List (CallsEv Msg)} {nm : Nat} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hest : c.state = .Established)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hle : ack.val ≤ c.send.una.val)
    (hkept : c2.congestion.recovery = c.congestion.recovery) :
    TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2 := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, oldRound, sameRound, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
      env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
      (Nat.le_of_lt env.max_lim) (Or.inl hest) hgo hlift hle
  rcases Nat.lt_or_eq_of_le hle with hold | heq
  · exact oldRound hold
  · exact sameRound (UScalar.eq_of_val_eq heq) hkept (hm.repair_sack_sync hft)

/-- **`AdvReactionOk` of a quiet ACK**: SEG.ACK at or below SND.UNA takes no
RTT sample and acknowledges no octet, so the receive's ACK obligations hold
for no congestion record (`peerFin_nonAdv_advReactionOk`). -/
theorem kept_quiet_adv_reaction_ok {config : RowPlaces}
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv)) m
      (rttOf (runsLaw laws) c sg.stamps ack tv) none none false (inc.own.any Ev.isRebuilt) := by
  have hs0 : sampOf (runsLaw laws) c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
  have hr0 : rttOf (runsLaw laws) c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
  rw [hs0, hr0]
  exact peerFin_nonAdv_advReactionOk hmatch0 env hft hiss_max hseg hack hgo hlift hnadv

/-- **What the receive tail of a `KeptJoinText` step keeps of the row the ACK check
left**: `FinTailKeep` (`kept_join_step`), the tail's ECN steps (`peerFin_tail_ecn`), the
retransmission timer (`kept_join_timers`); the ACK check keeps the row ESTABLISHED. -/
theorem kept_join_ack_tail
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (_hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (_hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (_hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (_hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (_hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (_hce : ce = true → arv.ce = true)
    (_hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (_hnet : network inc.pair = some net)
    (_hloc : m.localAddress = inc.pair.localSocket.address)
    (_hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (_hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (_hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (_hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (_hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (_htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : TcpLayerTopDataArriveOtherGoKeptFin.KeptJoinText laws c arv sg)
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :
    FinTailKeep c2 c' ∧ c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce ∧
      c'.timers.retransmit = c2.timers.retransmit ∧ c2.state = .Established := by
  obtain ⟨htk, -⟩ := TcpLayerTopDataArriveOtherGoKeptFin.kept_join_step hRows hslot env hseg hrst
    hsyn hack hfin hgo hrun hbytes hslice
  obtain ⟨-, -, -, hrt_k, -, -, -, -, -, -, -, -, -, -, hftw, -⟩ :=
    TcpLayerTopDataArriveOtherGoKeptFin.kept_join_timers (bts := bts) (m := m) (tv := tv) hrel _hR
      hRows hNB _hDue hslot hcs_nm hmatch0 _hrec env _hnow _hrecv hseg hbytes _hdata _hdisc _hce
      _hce_back _hnet _hloc _hdst _hsrc _hrr hrst hsyn hack hfin _hact hgo hrun _hlift _htv hslice
  have hest : c.state = .Established := hslice.1
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hslice.2.2.1
  obtain ⟨ackL, hliftL, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have ackStage := open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
    (hRows.cold_mask_sound _ _ hslot) hliftL hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  refine ⟨htk, peerFin_tail_ecn env hseg hrst hsyn hack hslice.2.2.1 hpass hgo hrun
    (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw), hrt_k, ?_⟩
  rw [hest] at hst2; exact hst2

/-- **`ReactionStep` of a receive whose text reaches a retained FIN on an ACK that does not
advance** (SEG.ACK at or below SND.UNA), URG set or clear (the urgent report `u` after the
arrival): the reaction list `keptReaction`. When the ACK check takes the SACK entry
(`advEntered`; RFC 6675 section 5, SEG.ACK = SND.UNA), its loss reaction
(`TcpLayerTopDataGeneralGoReactCong.same_ack_sack_entry_step`); otherwise the quiet reaction with
the recovery state kept (`nonAdv_entered_of_nodup`; with an ECN-Echo cut
`est_quiet_cut_step_and_latch_tail`, without one
`est_same_ack_quiet_step_and_latch_of_no_eceCut_tail`). The text carries octets, so it is no
duplicate ACK. -/
theorem kept_reaction_step
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {ds : fictionet_proto_tcp.segment.Summary}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
    (hrr : arv.returnRoute = none)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htext : TcpLayerTopDataArriveOtherGoKeptFin.KeptJoinText laws c arv sg)
    (hle : ack.val ≤ c.send.una.val)
    (hrep : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (htk : FinTailKeep c2 c')
    (tecn : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit) (est2 : c2.state = .Established)
    (u : Option Nat) :
    ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) [] none) m ::
          burstEs c.now.val none u none false)
      (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction c c2 c' ack sg c.now.val) := by
  obtain ⟨hest, -, -, -, textPosition, -, -, -, newText, -⟩ := htext
  have hnoadv := peerFin_noadv_of_le env hseg hlift hle
  have htext0 : sg.text ≠ 0#usize := by
    intro h0
    have : sg.text.val = 0 := by rw [h0]; rfl
    omega
  have e : burstEs c.now.val none u none false =
      TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report c.now.val (Report.urgent n)) := by
    cases u <;> rfl
  rw [e]
  obtain ⟨hEnt, hNEnt⟩ := TcpLayerTopDataArriveOtherGoKeptEntry.nonAdv_entered_of_nodup env
    hrec.records.2.1.fast_una_le (fun h => htext0 h.1) hgo hlift hle
  intro offer handed
  by_cases hEn : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
  · -- The SACK entry: its loss reaction.
    rw [TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_entered hEn]
    obtain ⟨hentered, hua⟩ := hEnt hEn
    obtain ⟨lifted0, liftRun0, -, exactAck⟩ :=
      TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
    rw [hlift] at liftRun0
    have hal : ack = lifted0 := TcpLayerArrive.ok_inj liftRun0
    have hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val :=
      exactAck.mpr (hal.symm.trans hua)
    have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
    have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
    have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen
      (by rw [hest]; intro h0; cases h0)
    have hiu : c.send.iss.val < c.send.una.val := by
      have := env.iss_le_una
      have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
      omega
    have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
    have hss0 := hmatch0.snd_sync hft hiss_max
    have hestL : established inc.agreed inc.proto = true := by
      unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now)
      (bts := tcpOcts bytes.val) (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen)
      hcs_nm hmatch0 hrec hnet hsyn
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hc2 : TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c) =
        TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val (ecnOn c) := by
      unfold TcpLayerTopDataGeneralGoReact.lossSuffix; rw [htk.congestion]
    rw [hc2]
    exact TcpLayerTopDataGeneralGoReactCong.same_ack_sack_entry_step (config.receive_bytes (slotRecordId at_ c)) key net
      (bufLaw laws) (runsLaw laws) env hmatch0 hiu
      (fun hfw2 => by rw [hest] at hfw2; cases hfw2) hgo hseg rfl hack hsyn hak
      (fun _ hq => htext0 hq.1) hentered htime (ecnOn c) u hrec.records.2.2.2 hrep hsackArg
      (by
        simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
          hrb.smss_cap hestL hrr (ce && ecnOn c) none none none [])
      (hrec.records.1.rtoStrict hft hiss_max) (hrec.records.1.newrenoNone hft hiss_max)
  -- No SACK entry: the quiet reaction, the recovery state kept.
  rw [TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_quiet hEn]
  have hrecKept : c2.congestion.recovery = c.congestion.recovery := hNEnt hEn
  by_cases hcut : eceCut c sg
  · exact (TcpLayerTopDataArriveOtherGoEceCut.est_quiet_cut_step_and_latch_tail (m := m)
      (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr hest hsyn
      hack hnoadv hgo htk.send htk.congestion htk.agreed tecn sameTimer
      (est2.trans hest.symm) (fun _ hq => htext0 hq.1) hrecKept hcut).1 [] u
  obtain ⟨hstep, -⟩ :=
    TcpLayerTopDataArriveQuietResidual.est_same_ack_quiet_step_and_latch_of_no_eceCut_tail
      (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr
      (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hsyn hack hnoadv hgo htk.send htk.congestion htk.agreed tecn sameTimer
      (est2.trans hest.symm) (fun _ _ hq => htext0 hq.1) hrecKept hcut
  exact hstep [] u

/-! ### The `KeptJoinUrgSlice` arm: URG set

RFC 9293 section 3.10.7.4, sixth check, then the eighth: `arrive_text` runs
`note_urgent` on the row the ACK and ECN steps left (RCV.UP raised, the user
told of urgent data past the octets consumed), then takes the text and the
retained FIN. The urgent report the run queued is
`TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg`. -/

/-- With no congestion record and no window-reduction entry, `AdvReactionOk`
does not read the urgent report (it only enters the trace the congestion
record and the reduction clause look at). -/
theorem advReactionOk_urg_of_noCong {cookie : Bool} {Message : Type} {lcfg : LocalConfig} {net : Network}
    {a : Agreed} {tr : List (Entry Message)} {x : Rx} {m : RecvMore} {optRtt : Option Nat}
    (u : Option Nat) (hr : AdvReactionOk lcfg net a tr x m optRtt none none false cookie) :
    AdvReactionOk lcfg net a tr x m optRtt u none false cookie := by
  obtain ⟨h1, h2, h3, -, -, h6, h7⟩ := hr
  refine ⟨h1, h2, h3, ?_, ?_, h6, h7⟩
  · intro _ hc
    cases hc
  · intro he
    cases he

/-- **The receive tail of a `KeptJoinUrgSlice` step** keeps the congestion state and
the send side the ACK check left, and the row ends in CLOSE-WAIT
(`TcpLayerTopDataGeneralGoHost.go_kept_join_send_cong` reads no URG bit). -/
theorem kept_urg_tail_keep
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hslice : KeptJoinUrgSlice laws c c2 c' arv sg ack) :
    c'.congestion = c2.congestion ∧ c'.send = c2.send ∧ c'.state = .CloseWait := by
  obtain ⟨hest, hkept, hverd, -, -, position, textPosition, lifted, textLifted,
    inOrder, newText, reaches⟩ := hslice
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  have hedge := (hwf.connected hft).edge_lt_limit
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  obtain ⟨sent, congested, closed⟩ :=
    TcpLayerTopDataGeneralGoHost.go_kept_join_send_cong (bufLaw laws) (runsLaw laws) env hwf.recv_ring
      hwf.early_runs hedge' hseg hrst hsyn hack hgo hrun hest
      (hRows.est_recv_fin at_ c hslot hest) hkept
      (TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.native_seg _ _ (bufLaw laws) hfin hkept
        hseg hsyn env.next_lim lifted textLifted inOrder newText (by
        have hroomK := (hwf.connected hft).window_storage
        exact hroomK)
        (Nat.lt_of_le_of_lt hseg.text_le (by omega)))
      hverd hbytes lifted textLifted inOrder newText reaches
  exact ⟨congested, sent, closed⟩

/-- **`AdvReactionOk` of a `KeptJoinUrgSlice` receive on an advancing ACK**:
`TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any` (in fast recovery
`adv_fast_reaction_ok_any`) with the tail facts of `kept_urg_tail_keep`; it holds for
every urgent report. -/
theorem kept_urg_adv_reaction_ok
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (_hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (_hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (_hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (_hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (_hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (_hce : ce = true → arv.ce = true)
    (_hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (_hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (_hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : KeptJoinUrgSlice laws c c2 c' arv sg ack)
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hcls : c.send.una.val < ack.val) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf (runsLaw laws) c sg.stamps ack tv))
        m (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (inc.own.any Ev.isRebuilt) := by
  obtain ⟨tailCong, tailSend, tailState⟩ :=
    kept_urg_tail_keep hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
  have hadv : c.send.una.val < ack.val := hcls
  have hest : c.state = .Established := hslice.1
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  by_cases hent : advEntered c c2 ack
  · -- the SACK entry: the pre-entry record, no `cwndReduced` (`adv_entry_reaction_ok_any`)
    intro q optUrg
    obtain ⟨hcg, hcr, -⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
      (t := c.now.val)).2.2.1 hent
    rw [hcg hadv, hcr]
    have hiu : c.send.iss.val < c.send.una.val := by
      have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
      by_contra hge
      have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
      rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
    exact TcpLayerTopCloseArriveClosingGoEntry.adv_entry_reaction_ok_any (ceHon := ce && ecnOn c)
      (q := q) (optUrg := optUrg) (bts := bts) (m := m) hrel hR hRows hslot hcs_nm hmatch0 hrec env
      hnow hseg hsyn hack hnet hdst hsrc hrr hgo tailSend hiu hlift hadv htv hent
  have hno_ent := hent
  obtain ⟨hcg, hcr, -⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
    (t := c.now.val)).2.1 hadv hno_ent
  rw [hcg, hcr]
  by_cases hf : c.congestion.recovery = .Fast
  · intro q optUrg
    rw [decide_eq_false (TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.records.2.1 hft hf)]
    exact (TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hf hno_ent)
  by_cases hcut : eceCut c sg
  · exact TcpLayerTopDataArriveOtherGoEceCut.est_adv_cut_reaction_ok hrel hR hRows hslot hcs_nm
      hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo hrun
      (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest)
      (hRows.est_recv_fin at_ c hslot hest) tailCong tailSend (by rw [tailState]; trivial) hfin
      (Or.inl hslice.2.2.1) hbytes hlift hadv htv hf hno_ent hcut
  intro q optUrg
  rw [decide_eq_false hcut]
  exact (TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any optUrg hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hf hno_ent hcut)

/-- **What the receive tail of a `KeptJoinUrgSlice` step keeps of the row the ACK
check left** (`kept_join_ack_tail`, which reads no URG bit): `note_urgent` writes
only RCV.UP, the reports, the cold receive fields and the cold mask, none of
`FinTailKeep`'s fields, the ECN state or the timers. -/
theorem kept_urg_ack_tail
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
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
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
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
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : KeptJoinUrgSlice laws c c2 c' arv sg ack)
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :
    FinTailKeep c2 c' ∧ c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce ∧
      c'.timers.retransmit = c2.timers.retransmit ∧ c2.state = .Established :=
  kept_join_ack_tail (s' := s') (m := m) (tv := tv) hrel hR hRows hNB hDue hslot hcs_nm hmatch0
    hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack
    hfin hact hgo hrun hlift htv (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice)
    hclk

/-- **The reports of the row a `KeptJoinUrgSlice` receive leaves**: the
row is CLOSE-WAIT; when `note_urgent` signalled (`urgentReport = some n`) the urgent
report is set with `n` octets left to the urgent pointer (`UrgentSet`), otherwise the
reports are kept (`arrive_fin` on ESTABLISHED and the final `owes` write no report). -/
theorem kept_urg_reports
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (_hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (_hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (_hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (_hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (_hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (_hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (_hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (_hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (_hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (_hce : ce = true → arv.ce = true)
    (_hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (_hnet : network inc.pair = some net)
    (_hloc : m.localAddress = inc.pair.localSocket.address)
    (_hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (_hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (_hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (_hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (_hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (_htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : KeptJoinUrgSlice laws c c2 c' arv sg ack)
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :
    c'.state = .CloseWait ∧
    (∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
      TcpLayerTopDataGeneralGo.UrgentSet c.reports c'.reports n) ∧
    (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none → c'.reports = c.reports) := by
  obtain ⟨-, hcw', -, -, -, -, -, -, hrepU, -⟩ :=
    TcpLayerTopDataArriveOtherGoKeptFin.kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo
      hrun hbytes (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice)
  refine ⟨hcw', fun n hn => ?_, fun hn => ?_⟩
  · unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at hn
    cases ht : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [ht] at hn; cases hn
    · simp only [ht, ↓reduceIte, Option.some.injEq] at hn
      obtain ⟨e1, -⟩ := hrepU.1 ht
      exact TcpLayerTopDataGeneralGo.UrgentSet.of_reports e1 hn
  · unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at hn
    cases ht : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · exact hrepU.2 ht
    · simp only [ht, ↓reduceIte, reduceCtorEq] at hn

end TcpLayerTopDataArriveOtherGoKeptQuiet
