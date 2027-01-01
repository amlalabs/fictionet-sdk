import TcpLayer.Lemmas.Data.Arrive.OtherGo.Kept.Quiet.OtherGoKeptJoinUrgKept.Quiet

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
open TcpLayerTopDataArriveQuietResidual (KeptJoinQuietSlice KeptJoinUrgSlice OtherGoKeptStepOf KeptFinStepOk KeptJoinCase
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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}


/-- **The urgent report of a `KeptJoinUrgSlice` receive against the log** (
RFC 9293 section 3.10.7.4, sixth check): `urgentReport c c' sg` is the report
`proc_rx_react_burst_ok` takes (`hurg_ok`, `hurg_new`), as
`TcpLayerTopDataGeneralGoTextUrg.urgent_report_log`: the retained FIN is not yet taken
in the log (`peerFinSeq` is none), and the run's `note_urgent` reads the row the ACK
and ECN steps left, whose RCV.NXT, RCV.UP, receive buffer and signalled flag are `c`'s. -/
theorem kept_urg_report_log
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
    (hslice : KeptJoinUrgSlice laws c c2 c' arv sg ack)
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :
    ∀ q samp,
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
      (∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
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
          ∃ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n ∧
            n = uOff - (receivedStream (entries inc.log)).length) := by
  intro q samp x
  have hest : c.state = .Established := hslice.1
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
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
  have hready : established inc.agreed (inc.proto ++ [.received x]) = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto x hsyn hestL
  obtain ⟨-, -, -, -, -, -, -, -, hrepU, -⟩ :=
    TcpLayerTopDataArriveOtherGoKeptFin.kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo
      hrun hbytes (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice)
  exact TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
    (x := x) hmatch0.butKarn hft (by rw [hest]; intro h0; cases h0) (by rw [env.phase]; intro h0; cases h0)
    hrfin hseg (phase_synchronized_of_established hready) rfl (fun ht => (hrepU.1 ht).2)

/-- **`ProcRowOk` of the row a `KeptJoinUrgSlice` receive leaves on an advancing
ACK**: `peerFin_est_kept_adv_procRowOk` with the urgent report
`urgentReport c c' sg` in the burst. -/
theorem kept_urg_adv_procRowOk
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
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hcls : c.send.una.val < ack.val)
    (hstep : ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv)) m ::
        burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
          (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
      (pinReaction c c2 c' ack sg c.now.val)) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv)
    let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    let es := burstEs x.t (rttOf (runsLaw laws) c sg.stamps ack tv) u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
      pinReaction c c2 c' ack sg c.now.val
    let rest := advRest (slotRecordId at_ c) x.t (rttOf (runsLaw laws) c sg.stamps ack tv) u (pinCong c c2 c' ack)
      (pinCwndRed c c2 ack sg) (pinReaction c c2 c' ack sg c.now.val)
    ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) ∧
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
  intro x u es rest
  obtain ⟨hurg_ok, hurg_new⟩ := kept_urg_report_log (s' := s') (m := m) (tv := tv) hrel hR hRows
    hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet
    hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk [] (sampOf (runsLaw laws) c sg.stamps ack tv)
  have hreact := kept_urg_adv_reaction_ok (s' := s') (bts := bts) (m := m) (tv := tv) hrel hR
    hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back
    hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk hcls
  exact (TcpLayerTopDataArriveOtherGoKeptFin.peerFin_est_kept_adv_procRowOk (s' := s') hrel hR
    hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back
    hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv
    (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice)
    hcls hclk hurg_ok hurg_new (hreact [] u) hstep).2

/-- **`ProcRowOk` of the row a `KeptJoinUrgSlice` receive leaves on a quiet ACK**
`peerFin_est_kept_quiet_procRowOk` with the urgent report
`urgentReport c c' sg` in the burst. -/
theorem kept_urg_quiet_procRowOk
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
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hcls : ack.val ≤ c.send.una.val) {ds : fictionet_proto_tcp.segment.Summary}
    (hrep : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (hbts : bts = tcpOcts bytes.val) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] none
    let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    let rs := TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction c c2 c' ack sg c.now.val
    let es := burstEs x.t none u none false ++ rs
    let rest := advRest (slotRecordId at_ c) x.t none u none false rs
    ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) ∧
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
  intro x u rs es rest
  have hest : c.state = .Established := hslice.1
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hcls
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen
    (by rw [hest]; intro h0; cases h0)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have hreact := advReactionOk_urg_of_noCong u
    (peerFin_nonAdv_advReactionOk (config := config.places (slotRecordId at_ c)) (key := key) (net := net) (bts := bts) (m := m)
      (ceHon := ce && ecnOn c) (q := []) hmatch0 env hft hiss_max hseg hack hgo hlift hnadv)
  obtain ⟨htk, tecn, hrt_k, hc2est⟩ := kept_urg_ack_tail (s' := s') (m := m) (tv := tv) hrel hR
    hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back
    hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk
  have hstep : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
    kept_reaction_step (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm
    hmatch0 hrec env hnow hseg hnet hrr hsyn hack hgo hlift
    (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice) hcls hrep hsackArg htk tecn hrt_k
    hc2est (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
  obtain ⟨hurg_ok, hurg_new⟩ := kept_urg_report_log (s' := s') (m := m) (tv := tv) hrel hR hRows
    hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet
    hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk [] none
  exact (peerFin_est_kept_quiet_procRowOk (s' := s') hrel hR hRows hNB hDue hslot hcs_nm hmatch0
    hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack
    hfin hact hgo hrun hlift htv hbts (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice)
    hcls hclk hurg_ok hurg_new hreact (by rw [hbts]; exact hstep)).2

/-- **The `KeptJoinUrgSlice` arm of `other_go`**: the text that reaches the
retained FIN carries URG (RFC 9293 section 3.10.7.4, sixth check: RCV.UP is
raised and the user is told of urgent data, then the eighth check takes the
FIN), on the advancing ACK of `otherGoKeptJoinAdv` or the quiet ACK of
`otherGoKeptJoinQuiet`; the urgent report is `urgentReport c c' sg`. -/
theorem otherGoKeptJoinUrg_kept : OtherGoKeptStepOf cookieKey deviceMtu @KeptJoinUrgSlice (fun _ _ => KeptFinStepOk) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hslice
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfinOk hingress hact hgo hrun
    hlift hsack hclk _ _ _ _ _ _ _ _ _ _ _ _
  have hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment := hfinOk
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hest : c.state = .Established := hslice.1
  obtain ⟨hcw', hsome, hnone⟩ := kept_urg_reports (s' := s') (m := m) (tv := tv) hrel hR hRows
    hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet
    hloc hdst hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk
  have hlog := kept_urg_report_log (s' := s') (m := m) (tv := tv) hrel hR hRows hNB hDue hslot
    hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc
    hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk
  have hnone' : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c :=
    fun h0 => by unfold rowPendingReports; rw [hnone h0]; exact ⟨rfl, rfl⟩
  rcases hslice.2.2.2.2.1 with hcls | hcls
  · have hreact := kept_urg_adv_reaction_ok (s' := s') (bts := bts) (m := m) (tv := tv) hrel hR
      hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back
      hnet hloc hdst hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk hcls
    -- `ReactionStep`: the pinned witnesses (`peerFin_est_bare_adv_reaction_step`)
    have hft : HasFourTuple c.state := by rw [hest]; trivial
    have hiu : c.send.iss.val < c.send.una.val := by
      have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
      by_contra hge
      have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
      rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
    have hack_le : ack.val ≤ c.send.max.val := by
      obtain ⟨ack', hlift', _, hle'⟩ := open_go_ack_lift env hgo
      rw [hlift] at hlift'
      obtain rfl := TcpLayerArrive.ok_inj hlift'
      exact hle'
    have hfinN : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
    obtain ⟨tailCong, tailSend, tailState⟩ :=
      kept_urg_tail_keep hRows hslot env hseg hrst hsyn hack (hfin) hgo hrun hbytes hslice
    have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
      have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
        intro ev hev te hte
        have h1 := hrel.clock_inv.host_time_le ev hev te hte
        have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
          rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
        rw [hnow]; omega
      exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    have hestL : established inc.agreed inc.proto = true := by
      unfold established
      rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest]))
      hcs_nm hmatch0 hrec hnet hsyn
    have hstep : ∀ q (optUrg : Option Nat),
        ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
          (entries inc.log ++
            Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
              (sampOf (runsLaw laws) c sg.stamps ack tv)) m ::
            burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (pinCong c c2 c' ack)
              (pinCwndRed c c2 ack sg))
          (pinReaction c c2 c' ack sg c.now.val) := fun q optUrg =>
      peerFin_est_bare_adv_reaction_step (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv) (q := q)
        (optUrg := optUrg) hR hcs_nm hmatch0 hrec env (Or.inl hest) hiu hseg hsyn hack hgo hlift
        hcls hack_le tailSend tailCong (by rw [tailState]; trivial) hrep hsack
        (fun at' h0 => by rw [hfinN] at h0; cases h0) htime
        (by simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
          hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf (runsLaw laws) c sg.stamps ack tv) none none q)
    obtain ⟨hok, hestR⟩ := kept_urg_adv_procRowOk (s' := s') (m := m) (tv := tv) hrel hR hRows hNB hDue
      hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
      hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk hcls
      (hstep [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
    obtain ⟨hurg_ok, hurg_new⟩ := hlog [] (sampOf (runsLaw laws) c sg.stamps ack tv)
    exact ⟨ce && ecnOn c, [], sampOf (runsLaw laws) c sg.stamps ack tv, _, _,
      TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg,
      other_go_procOut_of_procRowOk (hloss :=
        TcpLayerTopCloseArrivePeerFinResidual.pinReaction_loss_una c c2 c' ack sg c.now.val)
        [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
        (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (pinReaction c c2 c' ack sg c.now.val)
        hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce hce_back
        hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
        (fun hfw1 => by rw [hest] at hfw1; cases hfw1)
        (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
        hurg_ok hurg_new
        (hreact [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
        (fun e he => ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
          (t := c.now.val)).1 e he).1)
        (hstep [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
        hnone' hsome hok (by rw [hcw']; trivial) hestR⟩
  · have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hcls
    have hs0 : sampOf (runsLaw laws) c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
    have hr0 : rttOf (runsLaw laws) c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
    have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
    have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
    have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen
      (by rw [hest]; intro h0; cases h0)
    have hiu : c.send.iss.val < c.send.una.val := by
      have := env.iss_le_una
      have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
      omega
    have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
    have hreact := advReactionOk_urg_of_noCong (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
      (kept_quiet_adv_reaction_ok (config := config.places (slotRecordId at_ c)) (key := key) (net := net)
        (bts := bts) (m := m) (ce := ce) (tv := tv) hmatch0 env hft hiss_max hseg hack hgo hlift
        hnadv)
    obtain ⟨htk, tecn, hrt_k, hc2est⟩ := kept_urg_ack_tail (s' := s') (m := m) (tv := tv) hrel hR
      hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back
      hnet hloc hdst hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk
    obtain ⟨hok, hestR⟩ := kept_urg_quiet_procRowOk (s' := s') (m := m) (tv := tv) hrel hR hRows hNB hDue
      hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
      hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk hcls hrep hsack hbts
    have hstep : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
      kept_reaction_step (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm
      hmatch0 hrec env hnow hseg hnet hrr hsyn hack hgo hlift
      (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice) hcls hrep hsack htk tecn hrt_k
      hc2est (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
    obtain ⟨hurg_ok, hurg_new⟩ := hlog [] (sampOf (runsLaw laws) c sg.stamps ack tv)
    subst hbts
    exact ⟨ce && ecnOn c, [], sampOf (runsLaw laws) c sg.stamps ack tv, _, _,
      TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg,
      other_go_procOut_of_procRowOk (hloss := fun t y h => by
        have tailUna := (TcpLayerTopDataArriveOtherGoKeptFinWaitSync.ack_go_fin_una
          (laws := laws) env (by rw [hest]; exact Or.inl rfl) hgo hlift).2.1
        have sameUna : c'.send.una = c.send.una := by rw [htk.send, tailUna, ite_eq_right hnadv]
        exact TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_loss_una
          c c2 c' ack sg c.now.val t y sameUna h) [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none
        false (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction c c2 c' ack sg c.now.val)
        hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg rfl hrep hdisc hce hce_back
        hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
        (fun hfw1 => by rw [hest] at hfw1; cases hfw1)
        (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
        hurg_ok hurg_new
        hreact
        (fun e he =>
          (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_facts c c2 c' ack sg c.now.val e he).1)
        (by rw [hs0, hr0]; exact hstep)
        hnone' hsome (by rw [hs0, hr0]; exact hok) (by rw [hcw']; trivial)
        (by rw [hs0, hr0]; exact hestR)⟩

end TcpLayerTopDataArriveOtherGoKeptQuiet
