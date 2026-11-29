import TcpLayerTopDataArriveOtherGoCloseWait

/-! # Text that reaches a retained FIN on an ESTABLISHED row (`TcpLayerTopDataArriveOtherGoKeptFin`)

RFC 9293 section 3.10.7.4. An ESTABLISHED row holding the peer's FIN above
RCV.NXT (`TcpLayerArrive.KeptFin`, kept in the early runs) takes that FIN
once the text before it arrives (eighth check: "If the FIN bit is set ...
signal the user 'connection closing' ... enter the CLOSE-WAIT state"; the
native receive path takes the stored FIN when the in-order text reaches its
backing run). The segment itself carries no FIN.

`otherGoKeptJoinStep_holds` proves
`TcpLayerTopDataArriveQuietResidual.OtherGoKeptJoinStep`, the `KeptJoinSlice`
arm of `DataQuietGoLeafResidual.other_go` (advancing ACK without SACK entry
or ECN-Echo cut, URG clear, outside fast recovery, Reno or CUBIC without
growth past slow start), through
`TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk`:

* `est_adv_kept_join_reaction_ok`: the receive's `AdvReactionOk`;
* `peerFin_est_kept_adv_procRowOk`: `ProcRowOk` of the CLOSE-WAIT row, the
  processed decision with no queued position (the FIN's run was the last
  held run, so the early runs are empty), modelled on
  `TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_adv_procRowOk`
  with the text stage `TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin`
  and the receive refinement
  `TcpLayerTopDataGeneralGoTextOpen.retained_fin_receive_of_row`.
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
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietResidual (KeptJoinSlice OtherGoKeptJoinStep)

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoKeptFin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The receive tail of a `KeptJoinSlice` step** (`heard`, the Timestamps
and ECN steps, `arrive_text` taking the retained FIN, the final `owes`):
it keeps the congestion state and the send side the ACK check left, and the
row ends in CLOSE-WAIT (`TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin`
for the text stage). -/
theorem kept_join_tail_keep
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (_hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hslice : KeptJoinSlice laws c c2 c' arv sg ack) :
    c'.congestion = c2.congestion ∧ c'.send = c2.send ∧ c'.state = .CloseWait := by
  obtain ⟨hest, hkept, hverd, -, -, -, -, -, -, position, textPosition, lifted, textLifted,
    inOrder, newText, reaches⟩ := hslice
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  obtain ⟨sent, congested, closed⟩ :=
    TcpLayerTopDataGeneralGoHost.go_kept_join_send_cong (bufLaw laws) (runsLaw laws) env hwf.1
      hwf.2.2.2.2.2.2.2.1 hedge' hseg hrst hsyn hack hgo hrun hest
      (hRows.est_recv_fin at_ c hslot hest) hkept hfin hverd hbytes lifted textLifted inOrder
      newText reaches
  exact ⟨congested, sent, closed⟩

/-- **`AdvReactionOk` of a `KeptJoinSlice` receive**: the ACK stage's
congestion reaction (Reno, or CUBIC without growth past slow start, outside
fast recovery, no SACK entry, no ECN-Echo cut), as
`TcpLayerTopDataArriveQuietResidual.est_adv_cc_reaction_ok` for the tails
that keep the row ESTABLISHED; the text stage that takes the retained FIN
keeps the congestion state the ACK stage left. -/
theorem est_adv_kept_join_reaction_ok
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
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = false)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : KeptJoinSlice laws c c2 c' arv sg ack) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false := by
  obtain ⟨tailCong, tailSend, tailState⟩ :=
    kept_join_tail_keep hRows hslot hmatch0 env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
  obtain ⟨hest, -, hverd, -, hadv, hno_ent, hncut, hnf, hcc, -⟩ := hslice
  exact TcpLayerTopDataArriveQuietResidual.est_adv_cc_reaction_ok hrel hR hRows hslot hcs_nm
    hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun hest
    (hRows.est_recv_fin at_ c hslot hest) tailCong tailSend (by rw [tailState]; trivial) hfin
    hverd hbytes hlift hadv htv hnf hno_ent hncut hcc

/-- **The row a `KeptJoinSlice` receive leaves** (step a of
`peerFin_est_kept_adv_procRowOk`): the receive tail (`heard`, the Timestamps
and ECN steps, `arrive_text` taking the retained FIN, the final `owes`) keeps
every field of `FinTailKeep` the ACK check left, and the row is CLOSE-WAIT
with the FIN taken, RCV.NXT one past the FIN, the early runs cleared, the
window edge, IRS, reports and clock kept, the ACK owed, the unacknowledged
count stepped by the text (`text_taken`, saturating), and the ring holding
the octets through the FIN (`BackedFinReceiveBytes`). -/
theorem kept_join_step
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hslice : KeptJoinSlice laws c c2 c' arv sg ack) :
    TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c' ∧
    c'.state = .CloseWait ∧ c'.ack_owed = true ∧ c'.recv.fin = true ∧
    c'.recv.next.val = c.recv_cold.early_fin.val + 1 ∧ c'.early.len = 0#usize ∧
    c'.recv.edge = c.recv.edge ∧ c'.recv.irs = c.recv.irs ∧
    c'.reports = c.reports ∧ c'.now = c.now ∧
    c.recv.unacknowledged.val ≤ c'.recv.unacknowledged.val ∧
    c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 ∧
    ∃ (position textPosition : U64) (beforeFin : conn.Conn Bf Rn),
      seq.lift_seq c.recv.next sg.seq = ok position ∧
      position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
        ok textPosition ∧
      TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes (bufLaw laws) (runsLaw laws) c
        beforeFin sg bytes textPosition ∧
      c'.recv_buffer = beforeFin.recv_buffer ∧
      ((runsLaw laws).view c'.early.rows).length = ((runsLaw laws).view c.early.rows).length := by
  obtain ⟨hest, hkept, hverd, hurg, -, -, -, -, -, position, textPosition, lifted, textLifted,
    inOrder, newText, reaches⟩ := hslice
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
      (by rw [← hfl]; exact hfin)
  have hurg0 : (sg.flags &&& arrive.URG) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags)
      (by rw [← hfl]; exact hurg)
  obtain ⟨hm, hpass⟩ :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hrst hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralOpenBranch.aogw_go_tail _ _ _ _ c sg bytes sack sack_len ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hin : rxInWin c arv.segment = true := by
    have hmiss : rxMissing c arv.segment = false := by
      cases h0 : rxMissing c arv.segment
      · rfl
      · simp [rxVerd, h0] at hverd
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment
      · rfl
      · simp [rxVerd, hmiss, h0] at hverd
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hA : isAcc = true := by
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  obtain ⟨ackL, hliftL, hlo, hhi⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, hst2, hrecv2, _, _, _, _, hnow2, hrep2⟩ :=
    TcpLayerTopCloseArrivePeerFin.open_data_ack_go_fields hopen
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hliftL ⟨hlo, hhi⟩ hgo
  have hc2est : c2.state = .Established := by rw [hest] at hst2; exact hst2
  obtain ⟨hc5shape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any
      (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a (fun h => hc5b (fun hc => h hA hc))
  obtain ⟨hkeep, -⟩ := TcpLayerTopDataGeneralGo.go_stage_rx (bufLaw laws) (runsLaw laws) env hest
    hgo hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, -⟩ := hkeep
  obtain ⟨closed, consumed, next6, empty6, edge6, irs6, owed6, -, -, -, -, -, beforeFin, received,
    ring6, afterFin, finish, atFin, shapeBefore, _, _, shape6, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin (bufLaw laws) (runsLaw laws)
      h5recv h5st stageRing stageRuns stageFin
      (TcpLayerTopDataGeneralGo.go_stage_mask (bufLaw laws) (runsLaw laws) env hgo hc3 (hc4a hA)
        (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b)
      hwf.1 hwf.2.2.2.2.2.2.2.1 hedge' hrfin hkept lifted textLifted inOrder newText hfin0
      hbytes reaches hc6
  obtain ⟨-, -, hncl⟩ := htail hA
  obtain ⟨_u, -, hc'eq⟩ := hncl (by rw [closed]; intro h; cases h)
  obtain ⟨bfShape, bfRows⟩ := shapeBefore hurg0
  have bfNext : beforeFin.recv.next.val < seq.LIMIT.val := by
    rw [atFin]; exact Nat.lt_trans hkept.2 hedge'
  have bfFin : beforeFin.recv.fin = false :=
    (congrArg (fun x : conn.Conn Bf Rn => x.recv.fin) bfShape).trans
      (by change c5.recv.fin = false; rw [h5recv]; exact hrfin)
  have bfState : beforeFin.state = .Established :=
    (congrArg (fun x : conn.Conn Bf Rn => x.state) bfShape).trans (by change c5.state = _; exact h5st)
  obtain ⟨af, afRun, -, afSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    beforeFin bfNext
  rw [finish] at afRun
  obtain rfl := TcpLayerArrive.ok_inj afRun
  obtain ⟨_, _, _, _, _, hestF, -⟩ := afSpec bfFin
  obtain ⟨hoff, hon⟩ := hestF bfState
  have frame : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c' ∧
      c'.reports = c2.reports ∧ c'.now = c2.now ∧
      c'.recv.unacknowledged = core.num.U8.saturating_add c2.recv.unacknowledged 1#u8 ∧
      c'.early.rows = beforeFin.early.rows := by
    rw [hc'eq, shape6]
    cases hid : beforeFin.idle with
    | Off =>
      rw [hoff hid, bfShape, hc5shape]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, rfl, rfl⟩
    | On =>
      obtain ⟨_idl, _w, e, -⟩ := hon hid
      rw [e, bfShape, hc5shape]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, rfl, rfl⟩
  obtain ⟨keep, reports', now', unack', rows'⟩ := frame
  have unackBounds : c2.recv.unacknowledged.val ≤
        (core.num.U8.saturating_add c2.recv.unacknowledged 1#u8).val ∧
      (core.num.U8.saturating_add c2.recv.unacknowledged 1#u8).val ≤
        c2.recv.unacknowledged.val + 1 := by
    have cap : UScalar.max UScalarTy.U8 = 255 :=
      UScalar.max_UScalarTy_U8_eq.trans U8.max_eq
    have one : (1#u8).val = 1 := rfl
    have hb : c2.recv.unacknowledged.val ≤ 255 := by scalar_tac
    rw [core.num.U8.saturating_add_val_eq, cap, one]
    omega
  rw [hrecv2] at unackBounds
  refine ⟨keep, by rw [hc'eq]; exact closed, by rw [hc'eq]; exact owed6,
    by rw [hc'eq]; exact consumed, by rw [hc'eq]; exact next6, by rw [hc'eq]; exact empty6,
    by rw [hc'eq]; exact edge6, by rw [hc'eq]; exact irs6, reports'.trans hrep2,
    now'.trans hnow2, by rw [unack']; exact unackBounds.1, by rw [unack']; exact unackBounds.2,
    position, textPosition, beforeFin, lifted, textLifted, received,
    by rw [hc'eq]; exact ring6, ?_⟩
  rw [rows', bfRows]

/-- **`ProcRowOk` of the CLOSE-WAIT row after a `KeptJoinSlice` receive**: the
processed decision with no queued position, its burst the RTT sample (if
any) and the congestion record, no further reaction. Modelled on
`TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_adv_procRowOk`; the
peer's FIN comes from the retained FIN (`TcpLayerTopInv.kept_fin_backed`),
not from the segment, and the text before it is written to the ring. Also
returns the new state and the kept reports, which the `ProcOut` wrapper
reads. -/
theorem peerFin_est_kept_adv_procRowOk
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
    (hslice : KeptJoinSlice laws c c2 c' arv sg ack)
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv))
      m (rttOf c sg.stamps ack tv) none
      (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      false) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let cv : CongestionVars :=
      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt none (some cv) false ++ ([] : List (Entry Msg))
    let rest := advRest (slotRecordId at_ c) x.t optRtt none (some cv) false []
    c'.state = .CloseWait ∧ c'.reports = c.reports ∧
    ProcRowOk mem laws config key s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) := by
  sorry

/-- **`OtherGoKeptJoinStep`**: the `ProcOut` of a `KeptJoinSlice` receive,
from `est_adv_kept_join_reaction_ok`, `peerFin_est_kept_adv_procRowOk` and
`TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk`: no
queued position (`receiveQueueOk_nil`), no urgent report (URG clear), the
reports kept, no further reaction (`no_further_reactions`). -/
theorem otherGoKeptJoinStep_holds : OtherGoKeptJoinStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hslice hclk _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hest : c.state = .Established := hslice.1
  have hurg : arv.segment.header.flags.urg = false := hslice.2.2.2.1
  have hreact := est_adv_kept_join_reaction_ok (bts := bts) (m := m) (tv := tv)
    hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hfin hnet hdst hsrc hrr
    hgo hrun hbytes hlift htv hslice
  obtain ⟨hcw', hrep', hok⟩ := peerFin_est_kept_adv_procRowOk (s' := s') hrel hR hRows hNB hDue
    hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
    hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk (hreact [] none)
  have hnfr := TcpLayerTopDataGeneralGoReactInputs.no_further_reactions config.receive_bytes key
    net inc.agreed inc.start.isReopened
  exact ⟨ce && ecnOn c, [], sampOf c sg.stamps ack tv, _, _, none,
    TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk [] none
      (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩) false []
      hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce hce_back
      hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
      (fun hfw1 => by rw [hest] at hfw1; cases hfw1)
      (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
      (fun _ h0 => by cases h0)
      (by
        intro _ _ _ uOff hu
        rw [TcpLayerTopCloseArrivePeerFinInputs.rxUrgentOffset_none_of_no_urg _ _ _ hurg] at hu
        cases hu)
      (hreact [] none) (fun _ he => nomatch he) ((hnfr _ c.now.val).2.2)
      (fun _ => by unfold rowPendingReports; rw [hrep']; exact ⟨rfl, rfl⟩)
      (fun _ h0 => by cases h0) hok (by rw [hcw']; trivial)⟩

#print axioms kept_join_step
#print axioms otherGoKeptJoinStep_holds

end TcpLayerTopDataArriveOtherGoKeptFin
