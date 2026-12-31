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
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Total
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.TextOpenQueue
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # The receive side of a peer FIN taken in order (`TcpLayerTopCloseArrivePeerFinInOrderRecv`)

RFC 9293 section 3.10.7.4, seventh and eighth checks. Case (A) of
`TcpLayerTopCloseArriveFinTake.arrive_text_fin_board` (see
`TcpLayerTopCloseArrivePeerFinInOrder`): the text is taken whole, then the FIN.

* `peerFin_in_order_recv_fields`: the five receive fields of `RowMatchesInc`
  for the processed row, the text written to the ring
  (`TcpLayerTopDataGeneralGoTextFin.text_fin_accept`, case (A)); the reaction
  entries leave the receive log (`receive_obs_cwnd`).
* `peerFin_in_order_ring`: the ring and run facts `peerFin_procRowOk_of_match`
  takes.

`owed_sync` needs no new lemma: `peerFin_bare_owed_sync` reads only RCV.NXT not
moving back, RCV.NXT at most the old edge and the edge kept, which
`peerFin_in_order_ring` gives.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopCloseArriveFinTake (finFree TextFrame FinTakeKeep)
open TcpLayerTopDataProcText (ArriveTextOpenPost)
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinInOrderRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The receive tail of a peer FIN taken in order, as the receive-side lemmas read it: the
row `c5` the text stage starts from (the old row's receive side), its `arrive_text` run to
`c6`, the processed row `c6` up to `owes`, and the text taken whole to `y` before
`arrive_fin` (case (A) of `arrive_text_fin_board`). -/
theorem in_order_tail
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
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
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htaken : c'.recv.fin = true) :
    ∃ c5 c6 y : conn.Conn Bf Rn,
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled ∧
      c5.recv_cold.consumed = c.recv_cold.consumed ∧ ColdMaskSound c5 ∧
      (c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧
      arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      c' = { c6 with owes := c'.owes } ∧
      arrive.Conn.arrive_fin mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst y = ok c6 ∧
      y.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
      y.recv.next.val < c.recv.edge.val ∧ y.recv.edge = c.recv.edge ∧ y.recv.fin = false ∧
      y.state = c2.state ∧ c6.recv.fin = true ∧ c6.early.len = 0#usize ∧ TextFrame c5 y ∧
      TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) (runsLaw laws) c5 sg bytes
        (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) y.recv.next.val y.recv_buffer ∧
      (TcpLayerArrive.KeptFin c → c6.early.rows = c5.early.rows) := by
  have hopen : IsOpenDataState c.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft)
  obtain ⟨hcms2, h2recv, cold2, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) env hgo
  have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [e]; exact hst
    · exact Or.inr (Or.inr e)
    · rcases hst with e' | e' | e' <;> rw [e'] at e <;> cases e
  have hverdG : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c arv.segment := Or.inl hverd
  -- A row keeping a FIN holds text (`kept_fin_backed`).
  have hne0 : TcpLayerArrive.KeptFin c → ¬ c.early.len = 0#usize := by
    intro hk h0
    obtain ⟨r, hr, -⟩ := hmatch0.kept_fin_backed hft (by
      unfold keptPeerFin
      rw [ite_eq_left ⟨hfresh, hk.1, hk.2⟩]
      rfl)
    rw [h0, TcpLayerTopDataRunsMem.boardOf_zero] at hr
    cases hr
  obtain ⟨-, c3, c4, c5, c0, c6, y, a1, a2, a3, a4, a5, h5st, h5recv, h5buf, h5early, h5fin, hcms5,
    hrun6, -, -, hyfin, hynext, hylt, hyedge, hyfresh, hyst, hc6f, hc6l, hyT, hyB, -, -, hkrows,
    hfinal⟩ :=
    TcpLayerTopCloseArriveFinTakeKept.open_tail_shape_fin_taken (bufLaw laws) (runsLaw laws)
      env.next_lo env.next_lim env.wnd_le hwf.recv_ring hwf.early_runs hroom hle hedge' hnot hseg
      hrst hsyn hack hfin hverdG hfresh hnoKept hne0 hbytes hgo hrun h2st' h2recv hcms2 htaken
      (TcpLayerGoReplyOpen.go_ack_kept (bufLaw laws) (runsLaw laws) env hgo)
  have hin : rxInWin c arv.segment = true := rxInWin_of_accept hverd
  have hc'eq : ∃ u : Bool, c' = { c6 with owes := u } := by
    rcases hfinal with ⟨-, u, -, h⟩ | ⟨h, -⟩
    · exact ⟨_, h⟩
    · rw [hin] at h; cases h
  obtain ⟨u, hc'u⟩ := hc'eq
  have hc'shape : c' = { c6 with owes := c'.owes } := by rw [hc'u]
  rw [h5recv] at hynext hylt hyedge hyB
  obtain ⟨-, hcold5, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact env.next_lim) a1 a2 a3 a4 a5
  have hu5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by rw [hcold5, cold2]
  have hcons5 : c5.recv_cold.consumed = c.recv_cold.consumed := by rw [hcold5, cold2]
  exact ⟨c5, c6, y, h5st, h5recv, h5buf, h5early, h5fin, hu5, hcons5, hcms5, h2st', hrun6,
    hc'shape, hyfin, hynext, hylt, hyedge, hyfresh, hyst.trans h5st, hc6f, hc6l, hyT, hyB, hkrows⟩

/-- **The five receive fields of the processed row after a peer FIN taken in order** (text or
none): `rcv_sync`, `recv_buf_bytes`, `recv_early_bytes`,
`early_above_next` and `kept_fin_backed` of `c'` against the log after the arrival and its
reaction entries. The text and FIN stage is `text_fin_accept` (case (A): RCV.NXT past the FIN,
the FIN done, the text delivered, no run held); the reaction entries leave the receive log
(`receive_obs_cwnd`). -/
theorem peerFin_in_order_recv_fields
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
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
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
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
      ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true)
    (hes : ∀ e ∈ es, ReactEntry e) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.rcv_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_early_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.early_above_next.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.kept_fin_backed.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  intro x inc'
  have hopen : IsOpenDataState c.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen
  have hnss : c.state ≠ .SynSent := (TcpLayerTopCloseArrivePeerFin.open_data_state_ne hopen).2.2.2.2
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft)
  obtain ⟨c5, c6, y, h5st, h5recv, h5buf, h5early, h5fin, hu5, hcons5, hcms5, h2st', hrun6,
    hc', hyfin, hynext, hylt, hyedge, hyfresh, hyst, hc6f, hc6l, hyT, hyB, -⟩ :=
    in_order_tail hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin hverd
      hbytes hgo hrun htaken
  have hcg := TcpLayerTopDataGeneralGo.rx_clauses_congr (bufLaw laws) (runsLaw laws) h5recv hu5
    hcons5 h5fin h5buf h5early inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt (runsLaw laws) c5 inc.agreed inc.proto := hcg.1.mpr (hmatch0.rcv_sync hft hnss)
  have hbuf5 : RecvBufAt (bufLaw laws) c5 inc.agreed inc.proto
      (receivedStream (entries inc.log)).length := hcg.2.1.mpr (hmatch0.recv_buf_bytes hft hnss)
  have hearly5 : RecvEarlyAt (bufLaw laws) (runsLaw laws) c5 inc.agreed inc.proto :=
    hcg.2.2.mpr (hmatch0.recv_early_bytes hft hnss)
  -- The row keeps no FIN, or one at or after the segment's.
  have hdirect5 : ¬ TcpLayerArrive.KeptFin c5 ∨
      TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ≤
        c5.recv_cold.early_fin.val := by
    rcases hnoKept with h | ⟨-, h⟩
    · left
      change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val)
      rw [h5recv, h5fin]
      exact h
    · right
      rw [h5recv, h5fin]
      exact h
  have hmin : min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hruns := hwf.early_runs
  rw [hmin] at hruns
  have hk6 : keptPeerFin c6 = none :=
    (keptPeerFin_none_iff c6).2 (fun ⟨h, _, _⟩ => by rw [hc6f] at h; cases h)
  have hq6 : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
      (keptPeerFin c6).toList := by
    rw [hk6, hc6l, TcpLayerTopDataRunsMem.boardOf_zero]; rfl
  have hstate5 : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [h5st]; exact h2st'
  obtain ⟨hrcv6, hbuf6, hearly6⟩ :=
    TcpLayerTopDataGeneralGoTextFin.text_fin_taken (bufLaw laws) (runsLaw laws)
      (c := c5) (c' := c6) (X := y) (x := x) (by rw [h5recv]; exact hfresh) hseg
      hdata hsyn hfin hverd rfl (by rw [h5recv]; rfl) (by rw [h5recv]; rfl) hq6
      env.peer_syn hready (by rw [h5early, h5recv]; exact hruns)
      (by rw [h5recv]; exact env.next_lo) (by rw [h5recv]; exact hle)
      (by rw [h5recv]; exact env.wnd_le) (by rw [h5recv]; exact hedge') hrcv5 hbuf5 hearly5
      hdirect5 hyfin
      (by rw [h5recv]; exact hynext) (by rw [h5recv]; exact hylt) (by rw [h5recv]; exact hyedge)
      hyfresh (by rw [hyst]; exact h2st') hc6f hc6l hyT (by rw [h5recv]; exact hyB)
  have hws := cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es :=
    proto_procInc inc x m es
  have hagreed : inc'.agreed = inc.agreed := rfl
  have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    show receivedStream (entries (procInc inc (Entry.received x m :: es)).log) = _
    rw [procInc_entries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
      (fun e he => burstEntry_of_react (hes e he))
  obtain ⟨o_rs, o_pfin, o_rd, o_ro, o_po, o_ab, -, o_sa, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RcvSyncAt (runsLaw laws) c' inc'.agreed inc'.proto
    intro _ _
    rw [hc']
    unfold RcvSyncAt at hrcv6 ⊢
    rw [hproto, hagreed, o_rs, o_pfin, o_sa]
    exact hrcv6
  · change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RecvBufAt (bufLaw laws) c' inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length
    intro _ _
    rw [hc']
    unfold RecvBufAt at hbuf6 ⊢
    rw [hproto, hagreed, hdelivered, o_rd, o_po, o_ab]
    exact hbuf6
  · change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc'.agreed inc'.proto
    intro _ _
    rw [hc']
    unfold RecvEarlyAt at hearly6 ⊢
    rw [hproto, hagreed, o_ro, o_ab]
    exact hearly6
  · intro _ k hk
    have h0 : c'.early.len = 0#usize := by rw [hc']; exact hc6l
    rw [h0] at hk; simp at hk
  · intro _ h
    unfold keptPeerFin at h; rw [htaken] at h; simp at h

/-- **The ring and run facts of the processed row after a peer FIN taken in order** (what
`peerFin_procRowOk_of_match` takes): the ring keeps its size and well-formedness with the text
written (`FinTextReceiveBytes`), the open window fits the free room, no run is held, the run
table keeps its size (`arrive_text_open_total_frame_spec`), IRS and RCV.EDGE stay, and RCV.NXT
moves up to at most the old edge (to the FIN plus one). -/
theorem peerFin_in_order_ring
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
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
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htaken : c'.recv.fin = true) :
    (tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
        tcpShiftFor (config.places (slotRecordId at_ c)).receive_bytes.val ∧
      RingWf (bufLaw laws) c'.recv_buffer ∧
      ((bufLaw laws).view c'.recv_buffer.storage).length = (config.places (slotRecordId at_ c)).receive_bytes.val ∧
      c'.recv.edge.val - c'.recv.next.val ≤
        ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val) ∧
    ((runsLaw laws).view c'.early.rows).length = (config.places (slotRecordId at_ c)).early_runs.val ∧
    TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) ∧
    c'.early.len = 0#usize ∧
    c'.recv.irs = c.recv.irs ∧ c'.recv.edge = c.recv.edge ∧
    c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.next.val ≤ c.recv.edge.val := by
  have hopen : IsOpenDataState c.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen
  have hwf := hRows.slot_wf at_ c hslot
  have hwf0 := hwf
  have w_rc := hwf0.recv_storage
  have w_early_cap := hwf0.early_rows
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  obtain ⟨c5, c6, y, h5st, h5recv, h5buf, h5early, h5fin, -, -, hcms5, h2st', hrun6,
    hc', hyfin, hynext, hylt, hyedge, hyfresh, hyst, -, hc6l, hyT, hyB, hkrows⟩ :=
    in_order_tail hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin hverd
      hbytes hgo hrun htaken
  have hyopen : y.state = .Established ∨ y.state = .FinWait1 ∨ y.state = .FinWait2 := by
    rw [hyst]; exact h2st'
  obtain ⟨hbuf1, -, hedge1, hirs1⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame hyopen hyfresh (by omega) hyfin
  have hn1 := (TcpLayerArrive.arrive_fin_next _ _ _ _ y c6 hyfin).1
  change c6.recv.next.val = y.recv.next.val + (if y.recv.fin then 0 else 1) at hn1
  rw [hyfresh] at hn1
  simp only [Bool.false_eq_true, ↓reduceIte] at hn1
  have hirsY : y.recv.irs = c5.recv.irs := by
    unfold TcpLayerTopCloseArriveFinTake.TextFrame at hyT
    rw [hyT]
  dsimp only [TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes] at hyB
  obtain ⟨hX_ge, -, hwfY, hlenY, -, hblenY, -⟩ := hyB
  rw [h5recv] at hX_ge hblenY
  rw [h5buf] at hlenY hblenY
  -- the run table keeps its size across the text stage
  have hmin : min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  -- the run table keeps its size across the text stage
  have hrows6 : ((runsLaw laws).view c6.early.rows).length =
      ((runsLaw laws).view c.early.rows).length := by
    by_cases hk : TcpLayerArrive.KeptFin c
    · rw [hkrows hk, h5early]
    · obtain ⟨c6', hrun6', -, -, -, -, -, hrowsLen, -, -, -, -⟩ :=
        TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_frame_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) (runsLaw laws) c5 sg bytes (by rw [h5st]; exact h2st')
          (by rw [h5recv]; exact hfresh) hcms5 (by rw [h5buf]; exact hwf.recv_ring)
          (by rw [h5early, h5recv, h5buf]; exact hwf.early_runs)
          (by rw [h5recv]; exact hle) (by rw [h5recv]; exact env.next_lim)
          (by rw [h5recv]; exact hedge') hbytes
          (fun pos hpos => by
            obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
              (TcpLayerAcceptable.lift_seq_spec c5.recv.next sg.seq
                (by rw [h5recv]; have := env.next_lim; rewrite [seq.LIMIT_eq] at this; simpa using this))
            rw [hpos] at hp
            obtain rfl := TcpLayerArrive.ok_inj hp
            rw [hpv]
            unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
            rw [UScalarTy.Usize_numBits_eq]
            have := env.next_lo
            rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> split <;> omega)
          (by
            change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
              c5.recv_cold.early_fin.val < c5.recv.edge.val)
            rw [h5recv, h5fin]; exact hk)
          (Nat.lt_of_le_of_lt hseg.text_le (by decide))
      obtain rfl := TcpLayerArrive.ok_inj (hrun6'.symm.trans hrun6)
      rw [hrowsLen, h5early]
  have hlenc : c'.early.len = 0#usize := by rw [hc']; exact hc6l
  have hbufc : c'.recv_buffer = y.recv_buffer := by rw [hc']; exact hbuf1
  have hnextc : c'.recv.next.val = y.recv.next.val + 1 := by rw [hc']; exact hn1
  have hedgec : c'.recv.edge = c.recv.edge := by rw [hc']; exact hedge1.trans hyedge
  have hirsc : c'.recv.irs = c.recv.irs := by
    rw [hc']; exact hirs1.trans (hirsY.trans (by rw [h5recv]))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, hlenc, hirsc, hedgec, by omega, by omega⟩
  · rw [hbufc, hlenY]; exact hRows.rx_shift_eq at_ c hslot
  · rw [hbufc]; exact hwfY
  · rw [hbufc, hlenY]; exact w_rc
  · rw [hbufc, hlenY, hedgec, hnextc, hblenY]
    omega
  · rw [hc']; change ((runsLaw laws).view c6.early.rows).length = (config.places (slotRecordId at_ c)).early_runs.val
    rw [hrows6]; exact w_early_cap
  · refine ⟨by rw [hlenc]; exact Nat.zero_le _, ?_, fun _ hx => ?_⟩
    · simp [TcpLayerSackInv.boardOf, hlenc, TcpProtoSpec.SackRecovery.Apart]
    · simp [TcpLayerSackInv.boardOf, hlenc] at hx

end TcpLayerTopCloseArrivePeerFinInOrderRecv
