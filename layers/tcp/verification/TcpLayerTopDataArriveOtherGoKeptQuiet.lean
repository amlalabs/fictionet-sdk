import TcpLayerTopDataArriveOtherGoKeptFin

/-! # Quiet ACKs and URG on text that reaches a retained FIN (`TcpLayerTopDataArriveOtherGoKeptQuiet`)

RFC 9293 section 3.10.7.4. The arms of
`TcpLayerTopDataArriveQuietResidual.DataQuietGoLeafResidual.other_go` where an
ESTABLISHED row holding the peer's FIN above RCV.NXT (`TcpLayerArrive.KeptFin`)
takes in-order text that reaches the FIN's backing run, besides the advancing
ACK of `TcpLayerTopDataArriveOtherGoKeptFin.otherGoKeptJoinAdv`:

* `KeptJoinQuietSlice` (arms B2b and B2c): SEG.ACK at or below SND.UNA, the
  ACK check keeping recovery and the episode's sent count, no ECN-Echo cut,
  URG clear; `otherGoKeptJoinQuiet` through
  `TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk` with the
  quiet reaction `quietReaction c c' c.now.val false`:
  `kept_quiet_adv_reaction_ok` (no octet newly acknowledged),
  `kept_quiet_reaction_step` and `peerFin_est_kept_quiet_procRowOk`.
* `KeptJoinUrgSlice`: the same text with URG set; `otherGoKeptJoinUrg`.

`otherGoKeptJoinStep_holds` joins the three arms.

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
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietResidual (KeptJoinQuietSlice KeptJoinUrgSlice OtherGoKeptStepOf
  OtherGoKeptJoinStep otherGoKeptStepOf_or3 other_go_procOut_of_procRowOk)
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

namespace TcpLayerTopDataArriveOtherGoKeptQuiet

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`AdvReactionOk` of a quiet ACK**: SEG.ACK at or below SND.UNA takes no
RTT sample and acknowledges no octet, so the receive's ACK obligations hold
for no congestion record (`peerFin_nonAdv_advReactionOk`). -/
theorem kept_quiet_adv_reaction_ok
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)) m
      (rttOf c sg.stamps ack tv) none none false := by
  have hs0 : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
  have hr0 : rttOf c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
  rw [hs0, hr0]
  exact peerFin_nonAdv_advReactionOk hmatch0 env hft hiss_max hseg hack hgo hlift hnadv

/-- **`ReactionStep` of a `KeptJoinQuietSlice` receive** (SCAFFOLD): the quiet
reaction `quietReaction c c' c.now.val false` (nothing outside fast recovery,
`same_ack_no_eceCut_not_fast_cong_eq`; in fast recovery the congestion record
of the row the ACK check leaves, `same_ack_record_step`); the text stage that
takes the retained FIN keeps the congestion state the ACK check left. -/
theorem kept_quiet_reaction_step
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
    (hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hslice : KeptJoinQuietSlice laws c c2 c' arv sg ack) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val (rttOf c sg.stamps ack tv) none none false)
      (quietReaction c c' c.now.val false) := by
  sorry

/-- **`ProcRowOk` of the row a `KeptJoinQuietSlice` receive leaves** (SCAFFOLD):
CLOSE-WAIT, the reports kept, the processed decision with no queued position
(the FIN's run was the last held run), no RTT sample, no congestion record in
the burst, the quiet reaction after it. The analog of
`TcpLayerTopDataArriveOtherGoKeptFin.peerFin_est_kept_adv_procRowOk` for SEG.ACK
at or below SND.UNA (the ACK-check fields as in
`TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_nonAdv_procRowOk`). -/
theorem peerFin_est_kept_quiet_procRowOk
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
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
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = false)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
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
    (hslice : KeptJoinQuietSlice laws c c2 c' arv sg ack)
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let rs := quietReaction c c' c.now.val false
    let es := burstEs x.t optRtt none none false ++ rs
    let rest := advRest (slotRecordId at_ c) x.t optRtt none none false rs
    c'.state = .CloseWait ∧ c'.reports = c.reports ∧
    ProcRowOk mem laws config key s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) := by
  sorry

/-- **The `KeptJoinQuietSlice` arm of `other_go`** (arms B2b and B2c): the
`ProcOut` of the receive, from `kept_quiet_adv_reaction_ok`,
`kept_quiet_reaction_step`, `peerFin_est_kept_quiet_procRowOk` and
`other_go_procOut_of_procRowOk`: no queued position, no urgent report (URG
clear), the reports kept. -/
theorem otherGoKeptJoinQuiet : OtherGoKeptStepOf @KeptJoinQuietSlice := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hslice
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hclk _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hest : c.state = .Established := hslice.1
  have hurg : arv.segment.header.flags.urg = false := hslice.2.2.2.1
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hslice.2.2.2.2.1
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen
    (by rw [hest]; intro h0; cases h0)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have hreact := kept_quiet_adv_reaction_ok (config := config) (key := key) (net := net)
    (bts := bts) (m := m) (ce := ce) (tv := tv) hmatch0 env hft hiss_max hseg hack hgo hlift hnadv
  obtain ⟨hcw', hrep', hok⟩ := peerFin_est_kept_quiet_procRowOk (s' := s') hrel hR hRows hNB hDue
    hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
    hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk
  have hstep := kept_quiet_reaction_step (bts := bts) (m := m) (tv := tv) hrel hR hRows hslot
    hcs_nm hmatch0 hrec env hnow hseg hnet hrr hrst hsyn hack hfin hgo hrun hbytes hlift hslice
  exact ⟨ce && ecnOn c, [], sampOf c sg.stamps ack tv, _, _, none,
    other_go_procOut_of_procRowOk [] none none false (quietReaction c c' c.now.val false)
      hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce hce_back
      hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
      (fun hfw1 => by rw [hest] at hfw1; cases hfw1)
      (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
      (fun _ h0 => by cases h0)
      (by
        intro _ _ _ uOff hu
        rw [TcpLayerTopCloseArrivePeerFinInputs.rxUrgentOffset_none_of_no_urg _ _ _ hurg] at hu
        cases hu)
      hreact
      (fun e he => ⟨TcpLayerTopDataGeneralGoSameAckReact.quietReact_reaction
          (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val false e he),
        TcpLayerTopDataGeneralGoSameAckFields.quietReaction_time c c' c.now.val false e he⟩)
      hstep
      (fun _ => by unfold rowPendingReports; rw [hrep']; exact ⟨rfl, rfl⟩)
      (fun _ h0 => by cases h0) hok (by rw [hcw']; trivial)⟩

/-- **The `KeptJoinUrgSlice` arm of `other_go`** (SCAFFOLD): the text that
reaches the retained FIN carries URG (RFC 9293 section 3.10.7.4, sixth check:
RCV.UP is raised and the user is told of urgent data, then the eighth check
takes the FIN); the advancing ACK of `otherGoKeptJoinAdv` or the quiet ACK of
`otherGoKeptJoinQuiet`. -/
theorem otherGoKeptJoinUrg : OtherGoKeptStepOf @KeptJoinUrgSlice := by
  sorry

/-- **`OtherGoKeptJoinStep`**: the arms of `other_go` where the in-order text
reaches a retained FIN. -/
theorem otherGoKeptJoinStep_holds : OtherGoKeptJoinStep :=
  otherGoKeptStepOf_or3 TcpLayerTopDataArriveOtherGoKeptFin.otherGoKeptJoinAdv
    otherGoKeptJoinQuiet otherGoKeptJoinUrg

#print axioms otherGoKeptJoinQuiet
#print axioms otherGoKeptJoinStep_holds

end TcpLayerTopDataArriveOtherGoKeptQuiet
