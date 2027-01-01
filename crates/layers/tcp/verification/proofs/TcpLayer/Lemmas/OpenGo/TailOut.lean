import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Step
import TcpLayer.Lemmas.Close.Arrive.Closing.Host.GoTailTimeWait
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Cookie.Tag

/-! # The receive tail of a processed open row, by its state

`tail_out` splits the tail of `arrive_open_general_with` after a `Go` ACK
stage: a row that took the peer's FIN, or an open row whose tail is
`OpenTailOut`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (OpenEnv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoRowRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **The receive tail, by the row's state.** CLOSE-WAIT, CLOSING, LAST-ACK rows
have taken the peer's FIN (`recv_fin_state`, `closing_recv_fin`,
`lastAck_recv_fin`). ESTABLISHED, FIN-WAIT-1/2 rows have not (`est_recv_fin`,
`recv_fin_state`, `finWait2_recv_fin`); the ACK stage leaves one of them
(`ack_go_facts`) and the tail is `OpenTailOut` (`openTailOut`, with or without
the peer's FIN held beyond RCV.NXT). The segment is past the
first check (`goVerdict_of`). -/
theorem tail_out {net : TcpProtoSpec.Network}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c) (four : HasFourTuple c.state)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    ((c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) ∧ c.recv.fin = true) ∨
    ((c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧ c.recv.fin = false ∧
      TcpLayerTopOpenGoTail.OpenTailOut mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c c2 c' sg bytes ce arv.segment) := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of (config.receive_bytes (slotRecordId at_ c)) key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  by_cases hcl : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck
  · have hrfin : c.recv.fin = true := by
      rcases hcl with e | e | e
      · exact hrec.2.1.recv_fin_state.1 e
      · exact TcpLayerTopCloseArriveClosingHost.closing_recv_fin hm e
      · exact TcpLayerTopCloseArriveClosingGoStep.lastAck_recv_fin hm e
    exact Or.inl ⟨hcl, hrfin⟩
  · have hop : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 := by
      rcases henv.state with e | e | e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact absurd (Or.inl e) hcl
      · exact absurd (Or.inr (Or.inl e)) hcl
      · exact absurd (Or.inr (Or.inr e)) hcl
    have hrfin : c.recv.fin = false := by
      rcases hop with e | e | e
      · exact hRows.est_recv_fin at_ c hslot e
      · exact hrec.2.1.recv_fin_state.2 e
      · exact TcpLayerTopDataGeneralGoTakesText.finWait2_recv_fin hm e
    have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rcases h2st with e2 | ⟨-, e2⟩ | ⟨e1, -⟩
      · rw [e2]; exact hop
      · exact Or.inr (Or.inr e2)
      · exfalso; rcases hop with e | e | e <;> rw [e] at e1 <;> cases e1
    have hwf := hRows.slot_wf at_ c hslot
    have hle := (hwf.connected four).next_le_edge
    have edgeLimit := (hwf.connected four).edge_lt_limit
    have hroom := (hwf.connected four).window_storage
    have hedge : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le edgeLimit (Nat.sub_le _ _)
    have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next four)
    refine Or.inr ⟨h2st', hrfin, ?_⟩
    exact TcpLayerTopOpenGoTail.openTailOut (bufLaw laws) (runsLaw laws) henv (hwf.recv_wf (TcpLayerTopDataGeneralGoTakesText.TakesText.held hop))
      hwf.early_runs hroom hle hedge hnot hseg hflags.1 hflags.2.1 hflags.2.2 gv hrfin
      hbytes hack hrun h2st'

#print axioms tail_out

end TcpLayerTopOpenGoRowRecords
