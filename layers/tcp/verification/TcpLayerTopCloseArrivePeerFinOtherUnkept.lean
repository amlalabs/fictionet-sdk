import TcpLayerTopCloseArrivePeerFin
import TcpLayerTopCloseArrivePeerFinQueue
import TcpLayerTopCloseArriveFinTake
import TcpLayerTopHandshakeSynRecvGoTail
import TcpLayerTopDataGeneralGoTakesText
import TcpLayerTopDataGeneralGoRttInputs
import TcpLayerTopRowsInvPlus
import TcpLayerTopDataGeneralGoTextFin
import TcpLayerTopCloseArriveFinTakeKept

/-! # A peer FIN outside the routed cases keeps a FIN (`TcpLayerTopCloseArrivePeerFinOtherUnkept`)

RFC 9293 section 3.10.7.4, eighth check. On an open-data row, a peer `<FIN>` past the ACK check
that is not the CLOSE-WAIT duplicate, not the FIN taken in order on a row keeping none
(ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2, acceptable, `receiveArrival`'s FIN rule) and not a FIN
the run leaves untaken on a row keeping none, is on a row keeping a FIN (`KeptFin`):

- CLOSE-WAIT has taken the peer's FIN (`RowReads.recv_fin_state`), so CLOSE-WAIT is the
  duplicate;
- the run takes the FIN only in order below the window's edge (case (A) of
  `TcpLayerTopCloseArriveFinTake.arrive_text_fin_board`; in (B) and (C) the row is the FIN-free
  one, which has not taken it), so a FIN taken under the zero-window allowance (RCV.WND = 0,
  the window `[RCV.NXT, RCV.EDGE)` empty) is impossible and the segment was acceptable;
- a synchronized log (`OpenEnv.phase`) meets the FIN rule (`ready_of_synchronized`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoRttInputs (sampOf)
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinOtherUnkept

/-- **A peer FIN outside the routed cases is on a row keeping a FIN** (see the module comment):
`other_fin`'s domain on a row keeping no FIN is empty. -/
theorem kept_of_other_fin {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (hcw : ¬ (c.state = .CloseWait ∧ c.recv.fin = true))
    (hbare : ¬ ((c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) ∧
        c.recv.fin = false ∧ TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg ∧
        rxVerd c arv.segment = .accept ∧ c'.recv.fin = true ∧
        (established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
            (sampOf c sg.stamps ack tv))]) ||
          ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true))
    (hunt : ¬ (c'.recv.fin = false ∧
      (¬ TcpLayerArrive.KeptFin c ∨ TcpLayerTopDataGeneralGoTakesText.NoTextAtNext c arv.segment))) :
    TcpLayerArrive.KeptFin c := by
  by_contra hnk
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hst
  have hst3 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 := by
    have hcwf := hrec.2.1.recv_fin_state.1
    cases hs : c.state <;> simp only [IsOpenDataState, hs] at hst
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd ⟨hs, hcwf hs⟩ hcw
  have hfresh : c.recv.fin = false :=
    TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin hRows hslot hmatch0
      hrec.2.1.recv_fin_state hst3
  have htaken : c'.recv.fin = true := by
    cases h : c'.recv.fin
    · exact absurd ⟨h, Or.inl hnk⟩ hunt
    · rfl
  have hverdG : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c arv.segment :=
    TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key env hrst hsyn hack ⟨hv1, hv2⟩ hact
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft)
  obtain ⟨hcms2, h2recv, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) env hgo
  have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [e]; exact hst3
    · exact Or.inr (Or.inr e)
    · rcases hst3 with e' | e' | e' <;> rw [e'] at e <;> cases e
  obtain ⟨-, c3, c4, c5, c0, c6, -, -, -, -, -, -, h5recv, -, -, -, -, -, -, hpost0, -, hcase,
    hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_fin (bufLaw laws) (runsLaw laws)
      env.next_lo env.next_lim env.wnd_le hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hnot hseg
      hrst hsyn hack hfin hverdG hfresh hnk hbytes hgo hrun h2st' h2recv hcms2
  have h6fin : c6.recv.fin = true := by
    rcases hfinal with ⟨-, u, -, h⟩ | ⟨-, h⟩ <;> rw [h] at htaken <;> exact htaken
  have hf0 : c0.recv.fin = false := by
    have hp := hpost0
    dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at hp
    obtain ⟨heq0, -⟩ := hp
    rw [heq0, h5recv]; exact hfresh
  -- the FIN is taken in order below the edge: case (A)
  rcases hcase with ⟨x, -, -, hxlt, -, -, -, -, -, -, hxb, -, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, held⟩
  · have hacc : rxVerd c arv.segment = .accept := by
      rcases hverdG with h | ⟨-, hw, -⟩
      · exact h
      · exfalso
        unfold rxRcvWnd at hw
        have h1 := hxb.1
        have e1 : c5.recv.next = c.recv.next := by rw [h5recv]
        have e2 : c5.recv.edge = c.recv.edge := by rw [h5recv]
        rw [e1] at h1
        rw [e2] at hxlt
        omega
    exact hbare ⟨hst3, hfresh, Or.inl hnk, hacc, htaken,
      TcpLayerTopCloseArrivePeerFinQueue.ready_of_synchronized _ _ _ hsyn env.phase⟩
  · simp only at h6fin; rw [hf0] at h6fin; cases h6fin
  · obtain ⟨-, -, -, -, -, -, hf, -, -⟩ :=
      TcpLayerTopCloseArriveFinTake.finHeldBoard_frame _ _ _ _ (runsLaw laws) held
    rw [hf, hf0] at h6fin; cases h6fin


/-- **On a row keeping a FIN, a FIN whose text reaches RCV.NXT is taken** (RFC 9293 section
3.10.7.4): a peer `<FIN>` past the ACK check, not the CLOSE-WAIT duplicate, on a row keeping a
FIN, outside `PeerFinUntakenCase` (so the processed row has taken a FIN or the segment has new
text at RCV.NXT) leaves a row that has taken a FIN: new text in order on a kept row takes the
segment's FIN when it ends at or before the kept one, else reaches the kept one
(`TcpLayerTopDataGeneralGoTextFin.arrive_text_kept_inorder_taken`). -/
theorem taken_of_kept {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (hcw : ¬ (c.state = .CloseWait ∧ c.recv.fin = true))
    (hkept : TcpLayerArrive.KeptFin c)
    (hunt : ¬ (c'.recv.fin = false ∧
      (¬ TcpLayerArrive.KeptFin c ∨ TcpLayerTopDataGeneralGoTakesText.NoTextAtNext c arv.segment))) :
    c'.recv.fin = true := by
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hst
  have hst3 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 := by
    have hcwf := hrec.2.1.recv_fin_state.1
    cases hs : c.state <;> simp only [IsOpenDataState, hs] at hst
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd ⟨hs, hcwf hs⟩ hcw
  have hfresh : c.recv.fin = false :=
    TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin hRows hslot hmatch0
      hrec.2.1.recv_fin_state hst3
  cases hcf : c'.recv.fin
  swap
  · rfl
  exfalso
  -- The segment has new text at RCV.NXT.
  have htext : ¬ TcpLayerTopDataGeneralGoTakesText.NoTextAtNext c arv.segment :=
    fun hn => hunt ⟨hcf, Or.inr hn⟩
  unfold TcpLayerTopDataGeneralGoTakesText.NoTextAtNext at htext
  have hpos_eq : arv.segment.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : arv.segment.data.length = sg.text.val := hseg.text.symm
  rw [hpos_eq, hlen_eq] at htext
  have hlo : TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val := by omega
  have hhi : c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val := by
    omega
  have hverdG : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c arv.segment :=
    TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key env hrst hsyn hack ⟨hv1, hv2⟩ hact
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft)
  obtain ⟨hcms2, h2recv, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) env hgo
  have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [e]; exact hst3
    · exact Or.inr (Or.inr e)
    · rcases hst3 with e' | e' | e' <;> rw [e'] at e <;> cases e
  obtain ⟨-, c3, c4, c5, c6, a1, a2, a3, a4, a5, h5st, h5recv, h5buf, h5early, h5fin, hrun6, -,
      hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_any (bufLaw laws) (runsLaw laws)
      env.next_lo env.next_lim env.wnd_le hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hnot hseg
      hrst hsyn hack hverdG hfresh hbytes hgo hrun h2st' h2recv (fun _ => hcms2)
  obtain ⟨-, -, -, -, -, -, -, -, h5sound, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (isAcc := rxInWin c arv.segment) (by rw [h2recv]; exact env.next_lim) a1 a2 a3 a4 a5
  have hcms5 : ColdMaskSound c5 := h5sound hcms2
  have h6fin : c6.recv.fin = false := by
    rcases hfinal with ⟨-, u, -, h⟩ | ⟨-, h⟩ <;> rw [h] at hcf <;> exact hcf
  have hmin : min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hruns := hwf.2.2.2.2.2.2.2.1
  rw [hmin] at hruns
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hk5 : TcpLayerArrive.KeptFin c5 := by
    change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val
    rw [h5recv, h5fin]; exact hkept
  have hbacked : ∃ r ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c5.early.rows) c5.early.len,
      r.2 = c5.recv_cold.early_fin.val := by
    obtain ⟨r, hr, hr2⟩ := hmatch0.kept_fin_backed hft (by
      unfold keptPeerFin
      rw [ite_eq_left ⟨hfresh, hkept.1, hkept.2⟩]
      rfl)
    exact ⟨r, by rw [h5early]; exact hr, by rw [h5fin]; exact hr2⟩
  have htaken := TcpLayerTopDataGeneralGoTextFin.arrive_text_kept_inorder_taken
    (bufLaw laws) (runsLaw laws) (c := c5) (by rw [h5st]; exact h2st')
    (by rw [h5recv]; exact hfresh) (by rw [← hfl]; exact hfin) (by rw [← hfl]; exact hsyn)
    hbytes (Nat.le_trans hseg.text_le (by decide)) hcms5 (by rw [h5buf]; exact hwf.1)
    (by rw [h5early, h5recv]; exact hruns) (by rw [h5buf, h5recv]; exact hroom)
    (by rw [h5recv]; exact env.next_lo) (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge')
    hk5 hbacked (by rw [h5recv]; exact hlo) (by rw [h5recv]; exact hhi) hrun6
  rw [h6fin] at htaken
  cases htaken

end TcpLayerTopCloseArrivePeerFinOtherUnkept
