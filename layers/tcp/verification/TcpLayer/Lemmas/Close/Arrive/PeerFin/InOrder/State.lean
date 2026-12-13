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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Fin.Log
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc.Fin.ReceiveArrivalOpenFinTaken
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # A peer FIN taken in order: the log and the state moves (`TcpLayerTopCloseArrivePeerFinInOrderState`)

RFC 9293 section 3.10.7.4. For case (A) of `arrive_text_fin_board` (the
peer's FIN taken in order, after any text; `peerFin_in_order_step`):
`peerFin_in_order_log` gives the log after the arrival (`FinInOrder` at the
distance of the text taken, the decision's queue, the receive state of the
processed row, an ACK owed), and the three state syncs give the moves
ESTABLISHED -> CLOSE-WAIT, FIN-WAIT-1 -> CLOSING or TIME-WAIT and FIN-WAIT-2 ->
TIME-WAIT against the log, as the bare FIN's do.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible)
open TcpLayerTopDataGeneralGoSameAckCong
  (ColdKeep quietReaction same_ack_quiet_cong same_ack_round_cold same_ack_cong_sync_quiet)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed DecodedArrival)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_sync_state open_data_open_with_state open_data_ack_go_fields
  open_data_ack_always_go take_general_open_ticked take_general_open_ticked_closed arrivalClock_val
  fin_bit_u8_of_nat flags_fin_of_u8 peer_fin_returns peer_fin_acks_new)
open TcpLayerTopCloseArrivePeerFinGoRow (peerFin_go_row_fields)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArriveFinLog (FinInOrder bare_fin_in_order)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   established_fin finWait2_fin)
open TcpLayerTopCloseArriveFinTake (finTail_fin)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus
  (RowRecords deviceMtu RecordsInv deviceMtu TcpTopInvPlus)



open TcpLayerTopCloseArriveFinStep (finWait1_fin_closing)
open TcpLayerTopCloseArrivePeerFinInputs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinInOrder

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **The log of a peer FIN taken in order** (case (A); see the module comment): the text-stage
row `y` of `peerFin_in_order_step` and the FIN step from it, and the log after the arrival: the
FIN in order at distance `d` = SEG.SEQ + text - RCV.NXT (`fin_in_order_open`, RFC 9293 section
3.10.7.4, seventh and eighth checks), the decision queuing nothing (`ReceiveQueueOk`), the
receive state after it the processed row's (`RcvFinAt`) and an ACK owed (`needsAck`). -/
theorem peerFin_in_order_log
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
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
    (samp : Option UInt32)
    (hready : (established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) ||
      ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    ∃ y c6 : conn.Conn Bf Rn,
      y.state = c2.state ∧ y.send = c2.send ∧ y.now = c.now ∧ y.recv.fin = false ∧
      y.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧ y.recv.next.val < c.recv.edge.val ∧
      y.recv.next.val < seq.LIMIT.val ∧
      arrive.Conn.arrive_fin mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst y = ok c6 ∧
      c' = { c6 with owes := c'.owes } ∧ FinTailKeep c2 c' ∧
      c'.ack_owed = true ∧ c'.owes = true ∧
      FinInOrder inc.agreed inc.proto x rs0 (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val - c.recv.next.val) ∧
      UInt32.ofNat y.recv.next.val = rs0.next + UInt32.ofNat (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val - c.recv.next.val) ∧
      ReceiveQueueOk inc.agreed inc.proto x ∧
      RcvFinAt inc.agreed (inc.proto ++ [.received x]) c' ∧
      needsAck inc.agreed inc.proto x = true := by
  intro x
  have hopen : IsOpenDataState c.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hopen).2.2.2.2
  obtain ⟨c3, c4, c5, c0, y, c6, -, -, -, -, -, h5st, h5recv, h5buf, h5early, h5fin, hcms5,
    hsend5, hnow5, hrep5, hkeep25, hrun0, hpost0, hynext, hylt, hyedge, hyfresh, hyst2, hyT, hyK,
    hyB, hyU, hyfin, htk, hkeep6, hearly6, hrep6, hbuf6, hc'shape, hkeep2', hst', hack', howes',
    hnext', hedge', hearly', hrep', -⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env hst hfresh
      hnoKept hseg hrst hsyn hack hfin hverd hbytes hpass hgo hrun htaken
  have hysend : y.send = c2.send := (TcpLayerTopCloseArriveFinTake.textFrame_state hyT).2.trans hsend5
  have hynow : y.now = c.now := by
    have : y.now = c5.now := by rw [hyT]
    exact this.trans hnow5
  -- The receive state before (`RcvSyncAt` of `c`).
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, -, hsa1, -, hqu⟩ := hmatch0.rcv_sync hft hnss
  rw [env.rcv] at hrs
  obtain rfl := Option.some.inj hrs
  have hrfd' : rs0.finDone = false := hrfd.trans hfresh
  have hearly := hmatch0.recv_early_bytes hft hnss
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hruns := hwf.early_runs
  have hmin : min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  set b0 := TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len with hb0
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hq0 : ∀ y, y ∈ rs0.queued ↔ y ∈ TcpLayerTopDataRunsMem.boardSeqs b0 ∨ rs0.fin = some y :=
    TcpLayerTopDataGeneralGoTextSpec.queued_iff_board_or_fin (bufLaw laws) (runsLaw laws) c
      inc.agreed inc.proto rs0 (env.rcv) hrfd' hqu hearly
  -- The text taken, in the log's terms.
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by
    rw [hlen_eq]; exact Nat.le_trans hseg.text_le (by decide)
  dsimp only [TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes] at hyB
  obtain ⟨hy_ge, hcovF, -⟩ := hyB
  rw [h5recv] at hy_ge
  simp only [h5recv, h5early] at hcovF
  have hfin_lo : c.recv.next.val ≤
      TcpLayerAcceptable.lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length := by
    rw [hpos_eq, hlen_eq, ← hynext]; exact hy_ge
  have hfin_hi : TcpLayerAcceptable.lifted c.recv.next.val x.seg.header.seq.toNat +
      x.seg.data.length < c.recv.edge.val := by
    rw [hpos_eq, hlen_eq, ← hynext]; exact hylt
  have hcov : ∀ q, c.recv.next.val ≤ q →
      q < TcpLayerAcceptable.lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length →
      TcpLayerTopDataRunsMem.inBoard b0 q ∨
        max (TcpLayerAcceptable.lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q := by
    rw [hpos_eq, hlen_eq]
    intro q h1 h2
    exact (hcovF q h1 (by rw [hynext]; exact h2)).imp id (fun h => h.1)
  -- A FIN the row keeps is at or after the segment's (`KeptDirect`).
  have hrfin' : ∀ f, rs0.fin = some f → ∃ k, f = UInt32.ofNat k ∧
      TcpLayerAcceptable.lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length ≤ k ∧
      k < c.recv.edge.val := by
    intro f hf
    rw [hrfin hfresh] at hf
    unfold keptPeerFin at hf
    split at hf
    · rename_i hk
      obtain ⟨-, hk1, hk2⟩ := hk
      refine ⟨c.recv_cold.early_fin.val, (Option.some.inj hf).symm, ?_, hk2⟩
      rw [hpos_eq, hlen_eq]
      rcases hnoKept with h | ⟨-, h⟩
      · exact (h ⟨hk1, hk2⟩).elim
      · exact h
    · cases hf
  have hin := TcpLayerTopDataProcRfcFin.fin_in_order_open inc.agreed inc.proto x rs0 b0
    c.recv.next.val c.recv.edge.val hverd rfl hsyn hfin env.peer_syn hready env.rcv hrn hrfd'
    hrfin' hb0_win hq0 rfl rfl env.next_lo hle env.wnd_le hdlen hsa1 hfin_lo hfin_hi hcov
  obtain ⟨hrq, hrs', hpf', -⟩ := TcpLayerTopDataProcRfcFin.receiveArrival_open_fin_taken
    inc.agreed inc.proto x rs0 b0 c.recv.next.val c.recv.edge.val hverd rfl hsyn hfin env.peer_syn
    hready env.rcv hrn hrfd' hrfin' hb0_win hq0 rfl rfl env.next_lo hle env.wnd_le hdlen hsa1
    hfin_lo hfin_hi hcov rfl
  rw [hpos_eq, hlen_eq] at hin hrs' hpf'
  have hyn : UInt32.ofNat y.recv.next.val = rs0.next + UInt32.ofNat (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val - c.recv.next.val) := by
    rw [hrn, TcpLayerTopDataProcPos.ofNat32_add_eq, hynext]
    congr 1
    rw [← hynext]; omega
  refine ⟨y, c6, hyst2, hysend, hynow, hyfresh, hynext, hylt, by omega, hyfin, hc'shape, hkeep2', hack',
    howes', hin, hyn, hrq, ⟨_, hrs', ?_, ?_, ?_⟩,
    TcpLayerTopCloseArriveFinLog.needsAck_fin hin⟩
  · rw [hnext']
  · rw [htaken]
  · rw [hpf', htaken]; rfl

#print axioms peerFin_in_order_log

/-- **ESTABLISHED -> CLOSE-WAIT on a peer FIN taken in order** (`established_fin` on the text
stage's row). -/
theorem peerFin_est_in_order_state_sync
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {h : List LayerEv} (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    {init : List (Inc Msg)} (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hest : c.state = .Established)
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
    (samp : Option UInt32)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    c'.state = .CloseWait ∧ c'.ack_owed = true ∧ c'.owes = true ∧ FinTailKeep c2 c' ∧
    StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state ∧
    RcvFinAt inc.agreed (inc.proto ++ [.received x]) c' ∧
    needsAck inc.agreed inc.proto x = true := by
  intro x
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := slotWf_of_rowsInv hRows hslot
  have hst2 := (open_data_ack_go_fields hopen hwf (hRows.cold_mask_sound _ _ hslot) hlift hgo).state_after
  have hest2 : c2.state = .Established := by rw [hest] at hst2; exact hst2
  obtain ⟨y, c6, hyst, -, -, hyfresh, -, -, hylim, hfinRun, hc'shape, hkeep2', hack', howes', hfin_io,
    hyn, -, hrcv_at, hneed⟩ :=
    peerFin_in_order_log hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hpass hgo hrun htaken samp (Bool.or_eq_true_iff.mpr (Or.inl hready))
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  have hof : ourFinSeq inc.proto = none := (hmatch0.fin_sent_iff hft).2 (Or.inl hfin_none)
  have hact_row : ActiveRowInc deviceMtu mem laws s cs l at_ c inc :=
    ⟨hslot, (open_data_state_ne hopen).1, by rw [hcs_nm]; simp, hmatch0⟩
  have hncr : ∀ t, Event.closeRequested t ∉ inc.proto :=
    TcpLayerTopRecoverable.established_no_close_requested hRows hR hact_row hest hrel
  obtain ⟨-, hst6, -, -, -, -, -, hsync6, -, -⟩ :=
    established_fin (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
      (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
      (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
      y c6 inc.agreed inc.proto _ rs0 _ hfinRun (hyst.trans hest2) hyfresh
      hylim hfin_io hyn hof hncr
  have hst' : c'.state = c6.state := by rw [hc'shape]
  exact ⟨hst'.trans hst6, hack', howes', hkeep2', by rw [hst']; exact hsync6, hrcv_at, hneed⟩

#print axioms peerFin_est_in_order_state_sync

/-- **FIN-WAIT-2 -> TIME-WAIT on a peer FIN taken in order** (`finWait2_fin` on the text stage's
row). -/
theorem peerFin_finWait2_in_order_state_sync
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
    (samp : Option UInt32)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    c'.state = .TimeWait ∧ c'.ack_owed = true ∧ c'.owes = true ∧ FinTailKeep c2 c' ∧
    TwEntered c c' ∧
    StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state ∧
    RcvFinAt inc.agreed (inc.proto ++ [.received x]) c' ∧
    needsAck inc.agreed inc.proto x = true ∧
    TwExactAt inc.agreed (inc.proto ++ [.received x]) c' := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw2]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hopen).2.2.2.2
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := slotWf_of_rowsInv hRows hslot
  have hst2 := (open_data_ack_go_fields hopen hwf (hRows.cold_mask_sound _ _ hslot) hlift hgo).state_after
  have hfw2_2 : c2.state = .FinWait2 := by rw [hfw2] at hst2; exact hst2
  obtain ⟨y, c6, hyst, -, hnow5, hyfresh, -, -, hylim, hfinRun, hc'shape, hkeep2', hack', howes',
      hfin_io, hyn, -, hrcv_at, hneed⟩ :=
    peerFin_in_order_log hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hpass hgo hrun htaken samp (Bool.or_eq_true_iff.mpr (Or.inl hready))
  have hst' : c'.state = c6.state := by rw [hc'shape]
  have hofa0 : ourFinAcked inc.agreed inc.proto = true := by
    have hss := (hmatch0.state_sync hft).2.2.2
    rw [hfw2] at hss
    exact hss
  have hof : ∃ fs, ourFinSeq inc.proto = some fs := by
    unfold ourFinAcked at hofa0
    cases h0 : ourFinSeq inc.proto with
    | none => rw [h0] at hofa0; cases hofa0
    | some fs => exact ⟨fs, rfl⟩
  obtain ⟨fs, hof_eq⟩ := hof
  have hofa1 : ourFinAcked inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true := by
    have hsent_fin : ∃ at' : U64, c.send.fin = .Sent at' := by
      cases hsf : c.send.fin with
      | None =>
        have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inl hsf)
        rw [hof_eq] at h0; cases h0
      | Queued =>
        have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inr hsf)
        rw [hof_eq] at h0; cases h0
      | Sent at' => exact ⟨at', rfl⟩
    obtain ⟨at', hsent⟩ := hsent_fin
    have hfs_eq : fs = UInt32.ofNat at'.val := by
      have h0 := (hmatch0.fin_sent_iff hft).1 at' hsent
      rw [hof_eq] at h0; exact Option.some.inj h0
    have hfin_wf := ((hRows.slot_wf at_ c hslot).connected hft).fin_sent
    have hmax_buf := hRows.send_max_le_buf at_ c hslot hft
    have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hfw2]; intro h; cases h)
    have hiu : c.send.iss.val < c.send.una.val := by
      have := env.iss_le_una
      have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
      omega
    have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    have hinc_mem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨_, -, -, het0⟩ :=
      (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
    have hwr_le := TcpLayerTopCloseArriveCommon.written_le_sentNew_of_endpoint het0 hof_eq
    have hwr_eq := hmatch0.written_eq hft
    have htext_le : textStart c + c.send_buffer.len.val ≤ max c.send.max.val (textStart c) := by omega
    have hat_lt_una : at'.val < c.send.una.val := by
      by_contra hge
      have hle_at : c.send.una.val ≤ at'.val := by omega
      have hat_eq : at'.val = textStart c + c.send_buffer.len.val := (hfin_wf at' hsent).1 hle_at
      have hdiff_lt : at'.val - c.send.una.val < 2 ^ 31 := by
        have := env.flight_le
        unfold textStart at htext_le hat_eq
        omega
      have hlt_false : lt32 (UInt32.ofNat at'.val) (UInt32.ofNat c.send.una.val) = false := by
        simp only [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32, decide_eq_false_iff_not]
        omega
      unfold ourFinAcked at hofa0
      rw [hof_eq, hfs_eq, env.snd_una] at hofa0
      dsimp only at hofa0
      rw [hlt_false] at hofa0
      cases hofa0
    have hlen0 : c.send_buffer.len.val = 0 := (hfin_wf at' hsent).2 hat_lt_una
    have hmax_le_una : c.send.max.val ≤ c.send.una.val := by
      rw [hsent] at hmax_buf
      have hnotle : ¬ c.send.una.val ≤ at'.val := by omega
      simp only [hnotle, ↓reduceIte, hlen0, textStart, Nat.add_zero] at hmax_buf
      omega
    have hum_eq : c.send.una.val = c.send.max.val := by have := env.una_le_max; omega
    have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
    have huna_eq := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp) rfl hack hiss_some).1
    have hcond_f : (lt32 (sndState inc.agreed inc.proto).una arv.segment.header.ack &&
        le32 arv.segment.header.ack (sndState inc.agreed inc.proto).nxt) = false := by
      rw [env.snd_una, env.snd_nxt, hum_eq]
      cases h1 : lt32 (UInt32.ofNat c.send.max.val) arv.segment.header.ack with
      | false => rfl
      | true =>
        cases h2 : le32 arv.segment.header.ack (UInt32.ofNat c.send.max.val) with
        | false => rfl
        | true =>
          have h1t : (UInt32.ofNat c.send.max.val).toNat < 4294967296 :=
            (UInt32.ofNat c.send.max.val).toNat_lt
          have h2t : arv.segment.header.ack.toNat < 4294967296 := arv.segment.header.ack.toNat_lt
          simp only [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h1
          simp only [TcpLayerArrive.le32_nat, decide_eq_true_eq] at h2
          omega
    have huna_same :
        (sndState inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)])).una =
        (sndState inc.agreed inc.proto).una := by
      rw [huna_eq]
      have hx_ack : (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp).seg.header.ack =
          arv.segment.header.ack := rfl
      rw [hx_ack, hcond_f]
      rfl
    unfold ourFinAcked at hofa0 ⊢
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received, huna_same]
    exact hofa0
  obtain ⟨-, htw6, hsync6, -, -, -, htwex6⟩ :=
    finWait2_fin (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
      (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
      (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
      y c6 inc.agreed inc.proto _ rs0 _ hfinRun (hyst.trans hfw2_2)
      hyfresh hylim
      hfin_io hyn hof_eq hofa1 (by show c.now.val = y.now.val; exact congrArg UScalar.val hnow5.symm)
  have htw' : TwEntered c c' := by
    rw [hc'shape]
    exact ⟨htw6.state, htw6.retransmit, htw6.ack, htw6.persist, htw6.idle,
      by rw [← hnow5]; exact htw6.time_wait, htw6.wake, htw6.keep_alive, htw6.user_timeout,
      by rw [← hnow5]; exact htw6.far⟩
  have htwex' : TwExactAt inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) c' := by
    rw [hc'shape]; exact htwex6
  exact ⟨hst'.trans htw6.state, hack', howes', hkeep2', htw', by rw [hst']; exact hsync6,
    hrcv_at, hneed, htwex'⟩

#print axioms peerFin_finWait2_in_order_state_sync

private theorem peerFin_bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-- **FIN-WAIT-1 -> CLOSING or TIME-WAIT on a peer FIN taken in order** (`finWait1_fin_closing`
or `finWait2_fin` on the text stage's row). -/
theorem peerFin_finWait1_in_order_state_sync
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfw1 : c.state = .FinWait1) (hiss_max : c.send.iss.val < c.send.max.val)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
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
    (samp : Option UInt32)
    (hready : (established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) ||
      ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    (c'.state = .Closing ∨ c'.state = .TimeWait) ∧
    StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state ∧
    (c'.state = .TimeWait → TwEntered c c' ∧ TwExactAt inc.agreed (inc.proto ++ [.received x]) c' ∧
      c'.send.una = c'.send.max) ∧
    (c'.state = .Closing → c'.send.fin ≠ .None) ∧
    (c'.state = .Closing → ∀ a : U64, seq.lift_seq c.send.una sg.ack = ok a →
      (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < a.val then a.val else c.send.una.val) > at'.val)
        | _ => false) = false) := by
  intro x
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨c5, c6, hc5_st, hsend5, hc5_now, hrfin5, -, -, hylim, hrun_fin, hc'6, htk, -, -,
      hfin_io, hnext5_eq, -⟩ :=
    peerFin_in_order_log hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hpass hgo hrun htaken samp hready
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hst2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift hgo).state_after
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout', hin2'⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := ⟨hlo, hhi⟩
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout' (by intro h; cases h)
  have inRangeFacts := hin2' hrangeInside
  have hiss2 := inRangeFacts.iss_kept
  have huna2 := inRangeFacts.una_after
  have hmax2 := inRangeFacts.max_kept
  have hfin_cases := inRangeFacts.fin_transition
  have hfin_eq2 : c2.send.fin = c.send.fin := by
    refine peerFin_bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => (hfin_cases.1 h).2.2.2.2.1) (fun h => (hfin_cases.2 h).1 hfw1 |>.2.2.2.2.2.1)
  have h5fin : c5.send.fin = c.send.fin := by rw [hsend5]; exact hfin_eq2
  have h5una : c5.send.una = c2.send.una := by rw [hsend5]
  have h5max : c5.send.max = c.send.max := by rw [hsend5]; exact hmax2
  have h5una_ge : c.send.una.val ≤ c5.send.una.val := by rw [h5una, huna2]; split <;> omega
  have h5una_le : c5.send.una.val ≤ c.send.max.val := by rw [h5una, huna2]; split <;> [exact hhi; exact env.una_le_max]
  have hac : activeClose inc.agreed inc.proto = true := by
    have hfin_ne : c.send.fin ≠ .None := hmatch0.fin_in_closing (Or.inl hfw1)
    have hcl_any : List.any (entries inc.log) Entry.closeCall = true := (hmatch0.fin_called_iff hft).mp hfin_ne
    obtain ⟨e, he, hcc⟩ := List.any_eq_true.mp hcl_any
    cases e with
    | user t u =>
      cases u with
      | close =>
        have hpf0 : (peerFinSeq inc.agreed inc.proto).isSome = false := by
          obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hfw1]; intro h; cases h)
          exact hpf.trans hfresh
        have hmem_p : Event.closeRequested t ∈ inc.proto := by
          show Event.closeRequested t ∈ proj (entries inc.log)
          unfold proj; rw [List.mem_filterMap]
          exact ⟨.user t .close, he, rfl⟩
        exact TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested inc.agreed inc.proto hmem_p
          (by cases h0 : peerFinSeq inc.agreed inc.proto <;> simp [h0] at hpf0 ⊢)
      | _ => simp [Entry.closeCall] at hcc
    | _ => simp [Entry.closeCall] at hcc
  -- Determine whether our FIN is acknowledged by `c5.send.una`.
  have hofa_iff : ourFinAcked inc.agreed (inc.proto ++ [.received x]) =
      (match c.send.fin with | .Sent at' => decide (c5.send.una.val > at'.val) | _ => false) := by
    have hof_rx : ourFinSeq (inc.proto ++ [.received x]) = ourFinSeq inc.proto :=
      (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).2.2.2.2.1
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat c5.send.una.val := by
      have hss0 := hmatch0.snd_sync hft hiss_max
      have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
      have huna1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack hiss_some).1
      have hnew := peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env hiss_some hseg hack hgo hlift
      rw [huna1, h5una, huna2]
      by_cases hadv : c.send.una.val < ack.val
      · have h0 : acksNew inc.agreed inc.proto x = true := by rw [hnew]; exact decide_eq_true hadv
        unfold acksNew at h0; rw [huna1] at h0
        cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
            le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
        | false =>
          rw [hc] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
          rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h0; omega
        | true =>
          simp only [↓reduceIte, hadv]
          have hlif : ack.val % 4294967296 = sg.ack.val := by
            have hb2 : c.send.una.val < 2 ^ 62 := by
              have := env.una_le_max; have := env.max_lim
              rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this; omega
            have hl := TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hb2
            rw [hlift] at hl; simp only [Aeneas.Std.WP.spec_ok] at hl
            have hlt := sg.ack.hBounds; simp only [UScalarTy.U32_numBits_eq] at hlt
            have hlo0 : 4294967296 ≤ c.send.una.val := by
              have h1 := env.iss_lo; have h2 := env.iss_le_una
              rw [show seq.CYCLE.val = 4294967296 by rewrite [seq.CYCLE_eq]; decide] at h1; omega
            rw [hl]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
            split <;> omega
          change x.seg.header.ack = UInt32.ofNat ack.val
          have hxack : x.seg.header.ack = arv.segment.header.ack := rfl
          rw [hxack, hseg.ack]
          exact UInt32.ext (by simp; exact hlif.symm)
      · have h0 : acksNew inc.agreed inc.proto x = false := by rw [hnew]; exact decide_eq_false hadv
        unfold acksNew at h0; rw [huna1] at h0
        cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
            le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, hadv]; exact env.snd_una
        | true =>
          rw [hc] at h0; simp only [↓reduceIte] at h0
          rw [(Bool.and_eq_true_iff.mp hc).1] at h0; cases h0
    unfold ourFinAcked; rw [hof_rx]
    cases hsf : c.send.fin with
    | None =>
      have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inl hsf); rw [h0]
    | Queued =>
      have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inr hsf); rw [h0]
    | Sent at' =>
      have h0 := (hmatch0.fin_sent_iff hft).1 at' hsf; rw [h0]; dsimp only
      rw [huna_rx]
      obtain ⟨hat_ge_una, hat_max⟩ := hfin_flight at' hsf
      have hdiff_lt : c.send.max.val - c.send.una.val ≤ 1073741826 := env.flight_le
      simp only [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32]
      by_cases hgt : c5.send.una.val > at'.val
      · simp only [hgt, decide_true, decide_eq_true_eq]; omega
      · simp only [hgt, decide_false, decide_eq_false_iff_not]; omega
  -- Split on whether `c2.state = .FinWait2` (our FIN just got ACKed!) or `c2.state = .FinWait1`!
  cases hsf : c.send.fin with
  | Sent at' =>
    by_cases hgt : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
    · -- Our FIN is acknowledged: `c2.state = .FinWait2` → `c'.state = .TimeWait`!
      have h5st : c5.state = .FinWait2 := by rw [hc5_st]; simp [hfw1, hsf, hgt] at hst2; exact hst2
      have h5gt : c5.send.una.val > at'.val := by
        rw [h5una, huna2]; by_cases hlt : c.send.una.val < ack.val <;> simp only [hlt, ↓reduceIte] at hgt ⊢ <;> exact hgt
      have hofa' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true := by
        rw [hofa_iff, hsf]; exact decide_eq_true h5gt
      have hof_some : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) :=
        (hmatch0.fin_sent_iff hft).1 at' hsf
      obtain ⟨_, htw_ent6, hst_sync6, _, _, _, htw_ex6⟩ :=
        TcpLayerTopCloseArriveFinStep.finWait2_fin
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c5 c6 inc.agreed inc.proto x rs0 _ hrun_fin h5st hrfin5
          hylim
          hfin_io hnext5_eq hof_some hofa' (by rw [hc5_now]; rfl)
      have hst_tw : c'.state = .TimeWait := by rw [hc'6]; exact htw_ent6.state
      have htw_ent' : TwEntered c c' := by
        rw [hc'6]
        exact ⟨htw_ent6.state, htw_ent6.retransmit, htw_ent6.ack, htw_ent6.persist, htw_ent6.idle,
          by rw [htw_ent6.time_wait, hc5_now], htw_ent6.wake, htw_ent6.keep_alive,
          htw_ent6.user_timeout, by rw [htw_ent6.far, hc5_now]⟩
      have htw_ex' : TwExactAt inc.agreed (inc.proto ++ [.received x]) c' := by
        rw [hc'6]; exact htw_ex6
      have hum' : c'.send.una = c'.send.max := by
        obtain ⟨_, hat_max⟩ := hfin_flight at' hsf
        apply UScalar.eq_of_val_eq
        rw [htk.send, ← h5una, hmax2]
        omega
      refine ⟨Or.inr hst_tw, by rw [hc'6]; exact hst_sync6, fun _ => ⟨htw_ent', htw_ex', hum'⟩,
        (fun hcl => by rw [hst_tw] at hcl; cases hcl), (fun hcl => by rw [hst_tw] at hcl; cases hcl)⟩
    · -- Our FIN is NOT acknowledged: `c2.state = .FinWait1` → `c'.state = .Closing`!
      have h5st : c5.state = .FinWait1 := by rw [hc5_st]; simp [hfw1, hsf, hgt] at hst2; exact hst2
      have h5ngt : ¬ c5.send.una.val > at'.val := by
        rw [h5una, huna2]; by_cases hlt : c.send.una.val < ack.val <;> simp only [hlt, ↓reduceIte] at hgt ⊢ <;> exact hgt
      have hofa' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
        rw [hofa_iff, hsf]; exact decide_eq_false h5ngt
      obtain ⟨_, hcl6, _, _, _, _, _, hst_sync6, _, _⟩ :=
        TcpLayerTopCloseArriveFinStep.finWait1_fin_closing
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c5 c6 inc.agreed inc.proto x rs0 _ hrun_fin h5st hrfin5
          hylim
          (fun a0 ha0 => by rw [h5fin, hsf] at ha0; cases ha0; exact h5ngt)
          hfin_io hnext5_eq hac hofa'
      have hst_cl : c'.state = .Closing := by rw [hc'6]; exact hcl6
      refine ⟨Or.inl hst_cl, by rw [hc'6]; exact hst_sync6,
        (fun htw => by rw [hst_cl] at htw; cases htw),
        (fun _ => by rw [htk.send, hfin_eq2, hsf]; intro h; cases h),
        (fun _ a ha => by
          rw [hlift] at ha
          obtain rfl := TcpLayerArrive.ok_inj ha
          exact decide_eq_false hgt)⟩
  | None => exact absurd hsf (hmatch0.fin_in_closing (Or.inl hfw1))
  | Queued =>
    have h5st : c5.state = .FinWait1 := by rw [hc5_st]; simp [hfw1, hsf] at hst2; exact hst2
    have hofa' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
      rw [hofa_iff, hsf]
    obtain ⟨_, hcl6, _, _, _, _, _, hst_sync6, _, _⟩ :=
      TcpLayerTopCloseArriveFinStep.finWait1_fin_closing
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c5 c6 inc.agreed inc.proto x rs0 _ hrun_fin h5st hrfin5
        hylim
        (fun a0 ha0 => by rw [h5fin, hsf] at ha0; cases ha0)
        hfin_io hnext5_eq hac hofa'
    have hst_cl : c'.state = .Closing := by rw [hc'6]; exact hcl6
    refine ⟨Or.inl hst_cl, by rw [hc'6]; exact hst_sync6,
      (fun htw => by rw [hst_cl] at htw; cases htw),
      (fun _ => by rw [htk.send, hfin_eq2, hsf]; intro h; cases h),
      (fun _ _ _ => rfl)⟩

#print axioms peerFin_finWait1_in_order_state_sync

end TcpLayerTopCloseArrivePeerFinInOrder
