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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Queue.ReadyOfSynchronized
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.TextOpenQueue
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinOtherUnkept

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **A peer FIN outside the routed cases is on a row keeping a FIN** (see the module comment):
`other_fin`'s domain on a row keeping no FIN is empty. -/
theorem kept_of_other_fin {net : TcpProtoSpec.Network}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed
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
            (sampOf (runsLaw laws) c sg.stamps ack tv))]) ||
          ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true))
    (hunt : ¬ (c'.recv.fin = false ∧
      (¬ TcpLayerArrive.KeptFin c ∨ TcpLayerTopDataGeneralGoTakesText.NoTextAtNext c arv.segment))) :
    TcpLayerArrive.KeptFin c := by
  by_contra hnk
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hst
  have hst3 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 := by
    have hcwf := hrec.records.2.1.recv_fin_state.1
    cases hs : c.state <;> simp only [IsOpenDataState, hs] at hst
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd ⟨hs, hcwf hs⟩ hcw
  have hfresh : c.recv.fin = false :=
    TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin hRows hslot hmatch0
      hrec.records.2.1.recv_fin_state hst3
  have htaken : c'.recv.fin = true := by
    cases h : c'.recv.fin
    · exact absurd ⟨h, Or.inl hnk⟩ hunt
    · rfl
  have hverdG : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c arv.segment :=
    TcpLayerTopOpenGoTail.goVerdict_of (config.receive_bytes (slotRecordId at_ c)) key env hrst hsyn hack ⟨hv1, hv2⟩ hact
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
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
      env.next_lo env.next_lim env.wnd_le hwf.recv_ring hwf.early_runs hroom hle hedge' hnot hseg
      hrst hsyn hack hfin hverdG hfresh hnk hbytes hgo hrun h2st' h2recv hcms2
      (TcpLayerGoReplyOpen.go_ack_kept (bufLaw laws) (runsLaw laws) env hgo)
  have h6fin : c6.recv.fin = true := by
    rcases hfinal with ⟨-, u, -, h⟩ | ⟨-, left⟩
    · rw [h] at htaken; exact htaken
    · rw [left.row] at htaken; exact htaken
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
theorem taken_of_kept {net : TcpProtoSpec.Network}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed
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
    have hcwf := hrec.records.2.1.recv_fin_state.1
    cases hs : c.state <;> simp only [IsOpenDataState, hs] at hst
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd ⟨hs, hcwf hs⟩ hcw
  have hfresh : c.recv.fin = false :=
    TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin hRows hslot hmatch0
      hrec.records.2.1.recv_fin_state hst3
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
    TcpLayerTopOpenGoTail.goVerdict_of (config.receive_bytes (slotRecordId at_ c)) key env hrst hsyn hack ⟨hv1, hv2⟩ hact
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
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
      env.next_lo env.next_lim env.wnd_le hwf.recv_ring hwf.early_runs hroom hle hedge' hnot hseg
      hrst hsyn hack hverdG hfresh hbytes hgo hrun h2st' h2recv (fun _ => hcms2)
      (TcpLayerGoReplyOpen.go_ack_kept (bufLaw laws) (runsLaw laws) env hgo)
  obtain ⟨-, -, -, -, -, -, -, -, h5sound, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (isAcc := rxInWin c arv.segment) (by rw [h2recv]; exact env.next_lim) a1 a2 a3 a4 a5
  have hcms5 : ColdMaskSound c5 := h5sound hcms2
  have h6fin : c6.recv.fin = false := by
    rcases hfinal with ⟨-, u, -, h⟩ | ⟨-, left⟩
    · rw [h] at hcf; exact hcf
    · rw [left.row] at hcf; exact hcf
  have hmin : min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hruns := hwf.early_runs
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
    hbytes (Nat.le_trans hseg.text_le (by decide)) hcms5 (by rw [h5buf]; exact hwf.recv_ring)
    (by rw [h5early, h5recv]; exact hruns) (by rw [h5buf, h5recv]; exact hroom)
    (by rw [h5recv]; exact env.next_lo) (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge')
    hk5 hbacked (by rw [h5recv]; exact hlo) (by rw [h5recv]; exact hhi) hrun6
  rw [h6fin] at htaken
  cases htaken


/-- **No peer FIN is left outside the routed cases** (RFC 9293 section 3.10.7.4). Past the ACK
check on an open-data row, a peer `<FIN>` that is not the CLOSE-WAIT duplicate, not taken
directly (`KeptDirect`: no kept FIN, or one at or after the segment's), not left untaken and not
the kept-join case does not exist: the row keeps a FIN (`kept_of_other_fin`), the run takes a
FIN (`taken_of_kept`), the kept FIN's window is open so the segment was acceptable, the log is
synchronized, so the segment's FIN is past the kept one; outside the kept join the receive
geometry is `TailGeometry`, where text that stops before the kept FIN's run cannot pass the
kept FIN, and a taken FIN on a kept row comes from a segment reaching RCV.NXT
(`kept_taken_reaches_next`), which puts a bare FIN or old text at RCV.NXT, not past the kept
FIN. -/
theorem other_fin_empty {net : TcpProtoSpec.Network}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed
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
            (sampOf (runsLaw laws) c sg.stamps ack tv))]) ||
          ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true))
    (hunt : ¬ (c'.recv.fin = false ∧
      (¬ TcpLayerArrive.KeptFin c ∨ TcpLayerTopDataGeneralGoTakesText.NoTextAtNext c arv.segment)))
    (hkj : ¬ (TcpLayerArrive.KeptFin c ∧
      c.recv_cold.early_fin.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
      rxVerd c arv.segment = .accept ∧
      ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
      (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2))) :
    False := by
  have hkept : TcpLayerArrive.KeptFin c :=
    kept_of_other_fin hRows hslot hst hmatch0 hrec env hseg hv1 hv2 hrst hsyn hack hfin hact
      hbytes hgo hrun hcw hbare hunt
  have htaken : c'.recv.fin = true :=
    taken_of_kept hRows hslot hst hmatch0 hrec env hseg hv1 hv2 hrst hsyn hack hfin hact hbytes hgo
      hrun hcw hkept hunt
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hst
  have hst3 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 := by
    have hcwf := hrec.records.2.1.recv_fin_state.1
    cases hs : c.state <;> simp only [IsOpenDataState, hs] at hst
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd ⟨hs, hcwf hs⟩ hcw
  have hfresh : c.recv.fin = false :=
    TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin hRows hslot hmatch0
      hrec.records.2.1.recv_fin_state hst3
  have hkf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1
  have hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
  have hverdG : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c arv.segment :=
    TcpLayerTopOpenGoTail.goVerdict_of (config.receive_bytes (slotRecordId at_ c)) key env hrst hsyn hack ⟨hv1, hv2⟩ hact
  -- The kept FIN's window is open: the segment was acceptable.
  have hacc : rxVerd c arv.segment = .accept := by
    rcases hverdG with h | ⟨-, hw, -⟩
    · exact h
    · exfalso
      unfold rxRcvWnd at hw
      omega
  -- Not taken directly: the segment's FIN is past the kept one.
  have hpast : c.recv_cold.early_fin.val <
      TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val := by
    by_contra hle
    exact hbare ⟨hst3, hfresh, Or.inr ⟨hkept, by omega⟩, hacc, htaken,
      TcpLayerTopCloseArrivePeerFinQueue.ready_of_synchronized _ _ _ hsyn env.phase⟩
  -- Not the kept join: the receive geometry is `TailGeometry`.
  have hgeo : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg := by
    by_contra h
    exact hkj ⟨hkept, hpast, hacc, h, hst3⟩
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hmin : min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hruns := hwf.early_runs
  rw [hmin] at hruns
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  -- A taken FIN on the kept row comes from a segment reaching RCV.NXT.
  have hreach : TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val ∧
      c.recv.next.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val := by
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
        env.next_lo env.next_lim env.wnd_le hwf.recv_ring hwf.early_runs hroom hle hedge' hnot hseg
        hrst hsyn hack hverdG hfresh hbytes hgo hrun h2st' h2recv (fun _ => hcms2)
      (TcpLayerGoReplyOpen.go_ack_kept (bufLaw laws) (runsLaw laws) env hgo)
    obtain ⟨-, -, -, -, -, -, -, -, h5sound, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
        (isAcc := rxInWin c arv.segment) (by rw [h2recv]; exact env.next_lim) a1 a2 a3 a4 a5
    have h6fin : c6.recv.fin = true := by
      rcases hfinal with ⟨-, u, -, h⟩ | ⟨-, left⟩
      · rw [h] at htaken; exact htaken
      · rw [left.row] at htaken; exact htaken
    have hk5 : TcpLayerArrive.KeptFin c5 := by
      change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val
      rw [h5recv, h5fin]; exact hkept
    have h := TcpLayerTopCloseArriveFinTakeKept.kept_taken_reaches_next
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) c5 sg bytes (by rw [h5st]; exact h2st')
      (by rw [h5recv]; exact hfresh) (by rw [← hfl]; exact hfin) hsyn' (h5sound hcms2)
      (by rw [h5buf]; exact hwf.recv_ring) (by rw [h5early, h5recv]; exact hruns)
      (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
      (by rw [h5recv]; exact hedge') hbytes (by have := hseg.text_le; omega) hk5 hrun6 h6fin
    rw [h5recv] at h
    exact h
  rcases hgeo with hnk | ⟨-, position, textPosition, hlift, hadd, htle, htlt, held, hheld, hh2,
      hcap⟩ | ⟨-, hnt⟩ | ⟨-, -, hoff⟩
  · exact hnk hkept
  · -- Text stopping before the kept FIN's run cannot pass the kept FIN.
    have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    obtain ⟨p', hp', hp'v⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq (by have := env.next_lim; omega))
    rw [hlift] at hp'
    obtain rfl := TcpLayerArrive.ok_inj hp'
    have hsyn0 : ((sg.flags &&& arrive.SYN) != 0#u8) = false := by
      rw [TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn _) hsyn']
      rfl
    rw [hsyn0] at hadd
    have h0 : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
    obtain ⟨tp, htp, htpv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := position)
      (y := core.convert.num.FromU64Bool.from false) (by
        rw [h0]; have := position.hBounds; scalar_tac))
    rw [htp] at hadd
    obtain rfl := TcpLayerArrive.ok_inj hadd
    rw [h0] at htpv
    have hheld1 := TcpLayerTopDataRunsMem.apart_mem_lt hruns.apart hheld
    have hcapv : min (min (min (sg.text.val - (c.recv.next.val - tp.val))
        (c.recv.edge.val - c.recv.next.val))
        (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val) =
        c.recv_cold.early_fin.val - c.recv.next.val := by
      have e1 := hp'v
      have e2 := htpv
      have e3 := hpast
      have e4 := hroom
      omega
    rw [hcapv] at hcap
    omega
  · -- No text: the FIN at RCV.NXT, at or before the kept one.
    have ht0 : sg.text.val = 0 := by
      have : ¬ 0 < sg.text.val := hnt
      omega
    omega
  · -- Text off RCV.NXT: ahead of it, or old text ending at it.
    omega

end TcpLayerTopCloseArrivePeerFinOtherUnkept
