import TcpLayerTopCloseArriveClosingGoSyn
import TcpLayerTopCloseArriveClosingGoTiming
import TcpLayerTopCloseArrivePeerFinResidual

/-! # A segment without FIN on a CLOSE-WAIT row past the ACK check (`TcpLayerTopDataArriveOtherGoCloseWait`)

RFC 9293 section 3.10.7.4. A CLOSE-WAIT row has taken the peer's FIN
(`TcpLayerTopRowReads.RowReads.recv_fin_state`), so the segment's text is
ignored (seventh check, CLOSE-WAIT STATE: "This should not occur, since a FIN
has been received from the remote side. Ignore the segment text."), and our
FIN is not queued. The ACK check keeps the row in CLOSE-WAIT.

`closeWait_go_procOut`: `ProcOut` of the processed row, the CLOSE-WAIT arm of
`TcpLayerTopDataArriveQuietResidual.DataQuietGoLeafResidual.other_go`, through
`TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk`. The
processed row's `ProcRowOk` is
`TcpLayerTopCloseArriveClosingGoSyn.close_go_procRowOk_reads`, its
retransmission timer `TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_rto_armed`
(the old row's half `TcpLayerTopCloseArriveClosingGoRest.close_go_old_rto`, the
old row's `EcnHoldClock` from `ClockInv`). No urgent report is made (the
peer's FIN is taken, so `rxUrgentOffset` gives none, `hurg_new` is vacuous),
the reports are kept (`closeWait_go_ready`), and no out-of-order position is
queued past the receive state's. The named obligations of the step are those
of `other_go_procOut_of_procRowOk` and `close_go_procRowOk_reads`: the
receive's reactions (`AdvReactionOk`, `ReactionStep`) and the processed row's
`CloseGoRestFields`. Its `EcnHoldClock` is
`TcpLayerTopCloseArriveClosingGoTiming.close_go_ecn_hold_clock`, its
`no_pending_obl` `TcpLayerTopCloseArriveClosingGoReplies.close_go_no_pending_obl`
(the host reads the new log, `RecvOk` by `recvOk_go`).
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
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopCloseArriveClosingGoSyn (CloseGoRestFields)

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoCloseWait

/-- **`ProcOut` of a CLOSE-WAIT row after a segment without FIN past the ACK
check** (see the module comment), for the processed decision with no urgent
report and the receive state's queue. -/
theorem closeWait_go_procOut {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg))
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcw : c.state = .CloseWait)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hingress : Lookup.discardsIngress arv = false)
    (hact : ∀ ceHon q0 samp0, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q0 samp0))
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
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    -- the named obligations of the step
    (hreact :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) rs0.queued
        (sampOf c sg.stamps ack tv)
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m (rttOf c sg.stamps ack tv) none optCong emitCwndRed)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) rs0.queued
        (sampOf c sg.stamps ack tv)
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m ::
          burstEs c.now.val (rttOf c sg.stamps ack tv) none optCong emitCwndRed)
        rs)
    (single : c'.cc.cubic.epoch_active = true →
      ((burstEs c.now.val (rttOf c sg.stamps ack tv) none optCong emitCwndRed ++ rs).filter
        Entry.isCongestion).length ≤ 1)
    (hfields :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) rs0.queued
        (sampOf c sg.stamps ack tv)
      let es := burstEs x.t (rttOf c sg.stamps ack tv) none optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t (rttOf c sg.stamps ack tv) none optCong
        emitCwndRed rs
      CloseGoRestFields (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es))) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) rs0.queued samp
    let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
    let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc x m rest inc' none := by
  intro samp optRtt x es rest inc'
  have hst : IsOpenDataState c.state := by rw [hcw]; trivial
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inl hcw
  have hft : HasFourTuple c.state := by rw [hcw]; trivial
  -- CLOSE-WAIT has taken the peer's FIN.
  have hrfin : c.recv.fin = true := hrec.2.1.recv_fin_state.1 hcw
  obtain ⟨hfd, hpf⟩ :=
    TcpLayerTopDataArriveQuietResidual.open_data_peerFinSeq_isSome_eq_recv_fin hst hmatch0 env
  obtain ⟨hseg, -, -, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  -- the receive test accepts the segment, or it is outside the window with the zero-window
  -- allowance (RFC 9293 section 3.10.7.4, first check)
  have hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))) := by
    rcases TcpLayerTopDataArriveQuietResidual.rxVerd_accept_or_outsideWindow c arv.segment hv1 hv2
      with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, TcpLayerTopDataArriveQuietResidual.outsideWindow_zeroWindow_of_actionOk
        (config := config) (key := key) env c.now.val bts arv false [] none (hact false [] none) h0
        hrst hsyn
        hack⟩
  obtain ⟨hcw', -, -, -, -, hreports⟩ :=
    TcpLayerTopCloseArriveClosingGoRow.closeWait_go_ready (bufLaw laws) (runsLaw laws) env hcw
      hrfin hseg hrst hsyn hack hverd hgo hrun
  -- the clocks
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hnow' : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_rhi, -⟩ :=
    (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  -- the retransmission timer of the processed row with data outstanding
  have hcw_rto : c.state = .CloseWait → c'.send.una.val < c'.send.max.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock :=
    fun _ hlt =>
      TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_rto_armed (bufLaw laws) (runsLaw laws)
        env hmatch0 hcw hrfin hseg hrst hsyn hack hverd hgo hrun
        (TcpLayerTopCloseArriveClosingGoRest.close_go_old_rto hR hRows hDue hslot hcs_nm hmatch0
          env hst3)
        (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) o_rhi hs_le hnow' hlt
  have hretx : c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        (c'.send.fin = conn.Fin.Queued ∧ RowReadyOrDeferred c') ∨ c'.state = .Listen :=
    fun hlt =>
      TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_retransmit_armed (bufLaw laws)
        (runsLaw laws) env hmatch0 hcw hrfin hseg hrst hsyn hack hverd hgo hrun
        (hDue.unacked_retransmit_armed at_ c inc
          ⟨hslot, (by rw [hcw]; intro h0; cases h0), (by rw [hcs_nm]; simp), hmatch0⟩)
        (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) o_rhi hs_le hnow' hlt
  -- the processed row's ECN hold against the new clock
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, t_rhi, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTimers.close_go_timer_clauses hRows hNB hslot hcs_nm hmatch0 env
      hst3 hrfin hseg hrst hsyn hack hverd hgo hrun hs_le
  have hecn_hold_clock : EcnHoldClock c' s'.clock :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_ecn_hold_clock (bufLaw laws) (runsLaw laws) env
      hst3 hrfin hseg hrst hsyn hack hverd hgo hrun (hrel.clock_inv.row_ecn_hold_clock at_ c hslot)
      o_rhi t_rhi hs_le hnow'
  -- the reaction's entries and the call log after `l`
  have hes : ∀ e ∈ es, ReactEntry e := TcpLayerTopCloseArrivePeerFinResidual.burstEs_react hrs
  have hrest_log : toHostLog rest =
      es.map fun e => HostEv.conn (slotRecordId at_ c) (TcpLayerTopDataGeneralGoReads.reactTag e) := by
    have hr := TcpLayerTopDataGeneralGoAdvReact.toHostLog_advRest (slotRecordId at_ c) x.t optRtt
      none optCong emitCwndRed rs
    simpa [rest, es] using hr
  have hr_names : ∀ n ∈ names (toHostLog (procEv (slotRecordId at_ c) inc.pair x m :: rest)),
      n = slotRecordId at_ c := by
    intro n hn
    simp only [toHostLog, procEv, names, List.mem_cons] at hn
    rcases hn with hn | hn
    · exact hn
    · rw [hrest_log] at hn
      exact TcpLayerTopDataGeneralGoAdvRow.names_react _ es _ hn
  -- no out-of-order position is queued past the receive state's
  have hrq : ReceiveQueueOk inc.agreed inc.proto x := by
    cases htk : x.taken
    · exact TcpLayerTopDataGeneralGoTextStay.receiveQueueOk_untaken inc.agreed inc.proto x rs0 htk
        env.rcv rfl
    · unfold ReceiveQueueOk
      have harr : receiveArrival inc.agreed inc.proto (receiveState inc.agreed inc.proto) x =
          some rs0 := by
        unfold receiveArrival; rw [env.rcv]; simp [htk, hfd.trans hrfin]
      rw [harr]
      intro y hy
      exact hy
  -- the host reads the record's new log with no endpoint obligation pending
  obtain ⟨hsamp, -⟩ := TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs (config := config)
    (key := key) hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
      hrecv rfl hdisc hv2 hrst hsyn hack ce hce (fun h0 _ => hce_back h0)
      (fun required => (hmatch0.ecn_sync hft).2.2.1 required env.peer_syn)
      rs0.queued samp (hact _ _ _) hrq
      (fun sample hs => hsamp bts (ce && ecnOn c) rs0.queued sample hs)
  have hnpo := TcpLayerTopCloseArriveClosingGoReplies.close_go_no_pending_obl (m := m) hrel hR
    hRows hslot hst3 hrfin hcs_nm hmatch0 env hnow hnet hloc hdst hsrc
    (by rw [hrr]; intro h0; cases h0) hsyn hingress (ce && ecnOn c) rs0.queued samp hrecvx
    hrec.2.1.shift_off optRtt optCong emitCwndRed hreact rs hrs hstep
    (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) (slotRecordId at_ c) c'
  have issued : c.send.iss.val < c.send.una.val := by
    apply Nat.lt_of_le_of_ne env.iss_le_una
    intro same
    have eq : c.send.una = c.send.iss := UScalar.eq_of_val_eq same.symm
    rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 eq with state | state | state | state <;>
      rw [hcw] at state <;> cases state
  have establishedOld : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, (hmatch0.snd_sync hft (issued.trans_le env.una_le_max)).2.2.2.1,
      decide_eq_true issued]
    rfl
  have saved := TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft
    establishedOld
  -- `ProcRowOk` of the processed row
  have hok : ProcRowOk mem laws config key s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopCloseArriveClosingGoSyn.close_go_procRowOk_reads hR hRows hNB hDue hslot hcs_nm
      hmatch0 env hst3 hrfin hseg hrst hsyn hack hverd rfl rfl rfl rfl rfl rfl hgo hrun hes hs_le
      hr_names hcw_rto hretx hrec.2.1 hnpo hfields hecn_hold_clock issued single saved
  have hpeer : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
  exact TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk rs0.queued none optCong
    emitCwndRed rs hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc
    hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
    (fun hfw1 => by rw [hcw] at hfw1; cases hfw1) hrq (fun _ h0 => by cases h0)
    (by
      intro _ _ hnone
      exact absurd hpeer (by
        cases hp : peerFinSeq inc.agreed inc.proto with
        | none => simp
        | some v => rw [hp] at hnone; cases hnone))
    hreact hrs hstep
    (fun _ => by unfold rowPendingReports; rw [hreports]; exact ⟨rfl, rfl⟩)
    (fun _ h0 => by cases h0) hok (by rw [hcw']; trivial)

#print axioms closeWait_go_procOut

end TcpLayerTopDataArriveOtherGoCloseWait
